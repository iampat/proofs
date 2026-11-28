"""AlphaEvolve-style evolutionary harness for PiTower (`witness_search/evolver.py`).

Supports bounded evolutionary batches (max 25 generations per batch), ingests
negative constraints from `curriculum_memory/obstruction_log.jsonl`, tracks
per-generation fitness curves (`best_margin`, `mean_margin`, candidate counts),
and emits schema-validated candidates into `contracts/candidates/<candidate_id>.json`.

Clean entrypoints for `curriculum_memory/runner.py`:
- `run_rung1_calibration(...)`
- `run_rung4_batch(generations=25, obstruction_log_path=...)`
"""

from __future__ import annotations

import math
import random
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Literal

from contracts.schemas import (
    CANDIDATES_DIR,
    REPO_ROOT,
    CandidateRecord,
    ObstructionEntry,
    load_obstructions,
    save_candidate,
)
from witness_search.evaluator import verify_inequalities_iv
from witness_search.tracks import (
    TrackAGenome,
    TrackBGenome,
    TrackCGenome,
    evaluate_track_a,
    evaluate_track_b,
    evaluate_track_c,
    mutate_track_a,
    mutate_track_b,
    mutate_track_c,
    seed_rung1_genomes,
    seed_rung4_exploratory_genomes,
    seed_rung4_genomes,
)

MAX_GENERATIONS_PER_BATCH = 25
DEFAULT_OBSTRUCTION_LOG = REPO_ROOT / "curriculum_memory" / "obstruction_log.jsonl"

Genome = TrackAGenome | TrackBGenome | TrackCGenome


@dataclass(frozen=True)
class EvolutionConfig:
    """Configuration for a bounded evolutionary batch."""

    rung: int
    generations: int = 10
    population_size: int = 8
    elite_count: int = 3
    seed: int = 42
    precision_dps: int = 120
    cert_dps: int = 500
    max_emit: int = 6
    mode: Literal["exploratory", "constrained"] = "constrained"
    verify_emitted_500dps: bool = True
    output_dir: Path | None = None
    obstruction_log_path: Path | None = None

    def __post_init__(self) -> None:
        if self.rung not in (1, 2, 3, 4):
            raise ValueError(f"rung must be in 1..4 (got {self.rung})")
        if not (1 <= self.generations <= MAX_GENERATIONS_PER_BATCH):
            raise ValueError(
                f"generations must be in 1..{MAX_GENERATIONS_PER_BATCH} (got {self.generations})"
            )
        if self.population_size < 2:
            raise ValueError("population_size must be >= 2")


@dataclass(frozen=True)
class GenerationStats:
    """Per-generation empirical fitness curve point."""

    generation: int
    best_margin: float | None
    mean_margin: float | None
    finite_count: int
    infinite_penalty_count: int
    total_evaluated: int
    best_candidate_id: str | None
    best_track: str | None
    track_counts: dict[str, int] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class EvolutionRunResult:
    """Structured return object from `EvolutionEngine.run(...)` and rung entrypoints."""

    rung: int
    generations_run: int
    seed: int
    best_margin: float | None
    fitness_curve: list[GenerationStats]
    emitted_candidates: list[CandidateRecord]
    emitted_candidate_paths: list[Path]
    constraints_loaded: list[str]
    total_candidates_evaluated: int

    @property
    def candidates(self) -> list[CandidateRecord]:
        return self.emitted_candidates

    @property
    def curve(self) -> list[dict[str, Any]]:
        return [g.to_dict() for g in self.fitness_curve]

    @property
    def emitted_candidate_ids(self) -> list[str]:
        return [c.candidate_id for c in self.emitted_candidates]

    def to_dict(self) -> dict[str, Any]:
        return {
            "rung": self.rung,
            "generations_run": self.generations_run,
            "seed": self.seed,
            "best_margin": self.best_margin,
            "total_candidates_evaluated": self.total_candidates_evaluated,
            "constraints_loaded": list(self.constraints_loaded),
            "emitted_candidate_ids": self.emitted_candidate_ids,
            "emitted_candidate_paths": [str(p) for p in self.emitted_candidate_paths],
            "fitness_curve": [g.to_dict() for g in self.fitness_curve],
        }


def _evaluate_genome(
    genome: Genome,
    *,
    rung: int,
    generation: int,
    parent_id: str | None,
    precision_dps: int,
    cert_dps: int,
) -> CandidateRecord:
    if isinstance(genome, TrackAGenome):
        return evaluate_track_a(
            genome,
            rung=rung,
            generation=generation,
            parent_id=parent_id,
            precision_dps=precision_dps,
            cert_dps=cert_dps,
        )
    if isinstance(genome, TrackBGenome):
        return evaluate_track_b(
            genome,
            rung=rung,
            generation=generation,
            parent_id=parent_id,
            precision_dps=precision_dps,
        )
    return evaluate_track_c(
        genome,
        rung=rung,
        generation=generation,
        parent_id=parent_id,
        precision_dps=precision_dps,
        cert_dps=cert_dps,
    )


def _mutate_genome(
    genome: Genome,
    rng: random.Random,
    *,
    rung: int,
    negative_constraints: list[str],
    exploratory: bool = False,
) -> Genome:
    if isinstance(genome, TrackAGenome):
        return mutate_track_a(
            genome, rng, rung=rung, negative_constraints=negative_constraints
        )
    if isinstance(genome, TrackBGenome):
        return mutate_track_b(
            genome,
            rng,
            negative_constraints=negative_constraints,
            exploratory=exploratory,
        )
    return mutate_track_c(
        genome,
        rng,
        rung=rung,
        negative_constraints=negative_constraints,
        exploratory=exploratory,
    )


def _candidate_family_key(record: CandidateRecord) -> tuple[str, str, str, bool, bool]:
    family = str(
        record.parameters.get("family")
        or record.parameters.get("hypothesis_family")
        or record.title
    )
    uses_euler = bool(record.pi_identity.uses_pi_identity)
    vanished = bool(record.fitness.vanished_identically)
    return (record.track, record.target, family, uses_euler, vanished)


class EvolutionEngine:
    """AlphaEvolve-style bounded evolutionary search engine with obstruction memory."""

    def __init__(self, config: EvolutionConfig) -> None:
        self.config = config
        self.rng = random.Random(config.seed)
        self.obstructions: list[ObstructionEntry] = []
        self.negative_constraints: list[str] = []
        self._load_negative_constraints()

    def _load_negative_constraints(self) -> None:
        log_path = self.config.obstruction_log_path or DEFAULT_OBSTRUCTION_LOG
        if log_path.exists():
            self.obstructions = load_obstructions(log_path)
            seen: set[str] = set()
            for entry in self.obstructions:
                tag = f"[{entry.track}/{entry.failure_category}] {entry.negative_constraint}"
                if tag not in seen:
                    seen.add(tag)
                    self.negative_constraints.append(tag)

    def _initial_population(self) -> list[Genome]:
        exploratory = self.config.mode == "exploratory"
        if self.config.rung == 1:
            seeds: list[Genome] = list(seed_rung1_genomes())
        elif exploratory:
            seeds = list(seed_rung4_exploratory_genomes())
        else:
            seeds = list(seed_rung4_genomes())

        pop = list(seeds)
        while len(pop) < self.config.population_size:
            parent = self.rng.choice(seeds)
            pop.append(
                _mutate_genome(
                    parent,
                    self.rng,
                    rung=self.config.rung,
                    negative_constraints=self.negative_constraints,
                    exploratory=exploratory,
                )
            )
        return pop[: self.config.population_size]

    def run(self) -> EvolutionRunResult:
        """Execute up to `config.generations` (<= 25) evolutionary generations."""
        exploratory = self.config.mode == "exploratory"
        population: list[tuple[Genome, str | None]] = [
            (g, None) for g in self._initial_population()
        ]
        fitness_curve: list[GenerationStats] = []
        best_by_family: dict[tuple[str, str, str, bool, bool], tuple[Genome, CandidateRecord]] = {}
        total_evaluated = 0

        for gen in range(self.config.generations):
            evaluated: list[tuple[Genome, CandidateRecord]] = []
            # Use fast precision during intermediate evolution; re-certify at 500 dps on emission
            eval_cert_dps = 120 if self.config.verify_emitted_500dps else self.config.cert_dps

            for genome, parent_id in population:
                rec = _evaluate_genome(
                    genome,
                    rung=self.config.rung,
                    generation=gen,
                    parent_id=parent_id,
                    precision_dps=self.config.precision_dps,
                    cert_dps=eval_cert_dps,
                )
                evaluated.append((genome, rec))
                total_evaluated += 1

                fkey = _candidate_family_key(rec)
                prev = best_by_family.get(fkey)
                if prev is None or rec.fitness.effective_margin() < prev[1].fitness.effective_margin():
                    best_by_family[fkey] = (genome, rec)

            evaluated.sort(key=lambda pair: pair[1].fitness.effective_margin())

            finite_margins = [
                rec.fitness.effective_margin()
                for _, rec in evaluated
                if math.isfinite(rec.fitness.effective_margin())
            ]
            inf_count = len(evaluated) - len(finite_margins)
            best_rec = evaluated[0][1]
            best_margin = (
                best_rec.fitness.effective_margin()
                if math.isfinite(best_rec.fitness.effective_margin())
                else None
            )
            mean_margin = (
                sum(finite_margins) / len(finite_margins) if finite_margins else None
            )
            track_counts: dict[str, int] = {}
            for _, rec in evaluated:
                track_counts[rec.track] = track_counts.get(rec.track, 0) + 1

            fitness_curve.append(
                GenerationStats(
                    generation=gen,
                    best_margin=best_margin,
                    mean_margin=mean_margin,
                    finite_count=len(finite_margins),
                    infinite_penalty_count=inf_count,
                    total_evaluated=len(evaluated),
                    best_candidate_id=best_rec.candidate_id,
                    best_track=best_rec.track,
                    track_counts=track_counts,
                )
            )

            # Construct next generation: preserve diverse elites + mutate offspring
            elites = evaluated[: min(self.config.elite_count, len(evaluated))]
            next_pop: list[tuple[Genome, str | None]] = [
                (g, rec.candidate_id) for g, rec in elites
            ]

            # Maintain track diversity by seeding from best_by_family periodically
            family_pool = list(best_by_family.values())
            while len(next_pop) < self.config.population_size:
                if family_pool and self.rng.random() < 0.4:
                    parent_genome, parent_rec = self.rng.choice(family_pool)
                else:
                    parent_genome, parent_rec = self.rng.choice(elites)
                child = _mutate_genome(
                    parent_genome,
                    self.rng,
                    rung=self.config.rung,
                    negative_constraints=self.negative_constraints,
                    exploratory=exploratory,
                )
                next_pop.append((child, parent_rec.candidate_id))
            population = next_pop

        # Select promising candidates (negative margin first, then best diverse frontier records)
        ranked_families = sorted(
            best_by_family.values(),
            key=lambda pair: pair[1].fitness.effective_margin(),
        )
        promising: list[tuple[Genome, CandidateRecord]] = []
        if self.config.rung == 1:
            # Ensure balanced Rung 1 coverage across Track A (Padé / Siegel / Euler) and Track C (tet3)
            neg_a = [
                pair
                for pair in ranked_families
                if pair[1].track == "A_auxiliary_squeeze"
                and pair[1].fitness.effective_margin() < 0.0
            ]
            neg_c = [
                pair
                for pair in ranked_families
                if pair[1].track == "C_sublinear_fractional"
                and pair[1].fitness.effective_margin() < 0.0
            ]
            # Prioritize up to 3 Track A families and up to 3 Track C families
            promising.extend(neg_a[:3])
            promising.extend(neg_c[: max(1, self.config.max_emit - len(promising))])
            promising.sort(key=lambda pair: pair[1].fitness.effective_margin())
        elif self.config.rung == 4 and exploratory:
            # Exploratory Batch 1: emit one representative from every boundary & obstruction class
            # (missing-pi decoy probe, vanishing zero-estimate probe, Track A Cauchy barrier,
            # Track B Four/Six-Exp rank-deficit probes, Track C CF sublinear barrier).
            promising = list(ranked_families[: self.config.max_emit])
        else:
            promising = [
                pair for pair in ranked_families if pair[1].fitness.effective_margin() < 0.0
            ]
        # In constrained Rung 4, also emit top frontier barrier candidates from Tracks A/C so
        # @redteam-critic and @obstruction-curator have complete 3-track coverage.
        if self.config.rung == 4 and not exploratory:
            present_tracks = {rec.track for _, rec in promising}
            for pair in ranked_families:
                if pair in promising:
                    continue
                if pair[1].track not in present_tracks or len(promising) < self.config.max_emit:
                    promising.append(pair)
                    present_tracks.add(pair[1].track)
                if len(promising) >= self.config.max_emit:
                    break
        else:
            promising = promising[: self.config.max_emit]

        emitted_candidates: list[CandidateRecord] = []
        emitted_paths: list[Path] = []
        target_dir = self.config.output_dir or CANDIDATES_DIR

        for genome, rec in promising[: self.config.max_emit]:
            # Re-evaluate final emitted candidate at full 500-digit certification precision
            final_rec = _evaluate_genome(
                genome,
                rung=self.config.rung,
                generation=rec.generation,
                parent_id=rec.parent_id,
                precision_dps=self.config.precision_dps,
                cert_dps=self.config.cert_dps,
            )
            if self.config.verify_emitted_500dps and final_rec.inequalities:
                ok, failures = verify_inequalities_iv(
                    final_rec.inequalities, precision_dps=self.config.cert_dps
                )
                if not ok:
                    raise RuntimeError(
                        f"Emitted candidate {final_rec.candidate_id} failed 500-dps self-audit: {failures}"
                    )
            path = save_candidate(final_rec, directory=target_dir)
            emitted_candidates.append(final_rec)
            emitted_paths.append(path)

        overall_best = min(
            (g.best_margin for g in fitness_curve if g.best_margin is not None),
            default=None,
        )
        return EvolutionRunResult(
            rung=self.config.rung,
            generations_run=len(fitness_curve),
            seed=self.config.seed,
            best_margin=overall_best,
            fitness_curve=fitness_curve,
            emitted_candidates=emitted_candidates,
            emitted_candidate_paths=emitted_paths,
            constraints_loaded=list(self.negative_constraints),
            total_candidates_evaluated=total_evaluated,
        )


def run_rung1_calibration(
    *,
    generations: int = 8,
    output_dir: Path | None = None,
    candidates_dir: Path | None = None,
    obstruction_log_path: Path | None = None,
    seed: int = 42,
) -> EvolutionRunResult:
    """Run Rung 1 evolutionary calibration on `tet2_pi` (Track A) and `tet3_pi` (Track C).

    Emits schema-validated Rung 1 calibration candidates with `margin < 0`,
    non-vanishing certificates, `exp(i*pi) + 1 = 0`, and 500-digit audited
    inequalities into `contracts/candidates/` (or `output_dir`).
    """
    cfg = EvolutionConfig(
        rung=1,
        generations=generations,
        population_size=8,
        elite_count=4,
        seed=seed,
        precision_dps=120,
        cert_dps=500,
        max_emit=6,
        verify_emitted_500dps=True,
        output_dir=output_dir or candidates_dir,
        obstruction_log_path=obstruction_log_path,
    )
    engine = EvolutionEngine(cfg)
    return engine.run()


def run_rung4_exploratory_batch(
    *,
    generations: int = 18,
    obstruction_log_path: Path | None = None,
    output_dir: Path | None = None,
    candidates_dir: Path | None = None,
    seed: int = 101,
    batch_id: int = 1,
) -> EvolutionRunResult:
    """Run Batch 1 exploratory boundary & obstruction-mapping Rung 4 batch (<= 25 generations).

    Deliberately probes boundary failure modes across Tracks A, B, and C (omitted Euler
    identity, over-constrained vanishing Siegel auxiliary without zero estimate, Cauchy-vs-Siegel
    asymptotic growth barrier, Four/Six-Exponentials rank deficit, and CF sublinear barrier)
    so `@redteam-critic` and `@obstruction-curator` populate `obstruction_log.jsonl`.
    """
    if not (1 <= generations <= MAX_GENERATIONS_PER_BATCH):
        raise ValueError(
            f"Rung 4 batch generations must be in 1..{MAX_GENERATIONS_PER_BATCH} (got {generations})"
        )
    cfg = EvolutionConfig(
        rung=4,
        generations=generations,
        population_size=10,
        elite_count=4,
        seed=seed + batch_id * 13,
        precision_dps=120,
        cert_dps=500,
        max_emit=7,
        mode="exploratory",
        verify_emitted_500dps=True,
        output_dir=output_dir or candidates_dir,
        obstruction_log_path=obstruction_log_path or DEFAULT_OBSTRUCTION_LOG,
    )
    engine = EvolutionEngine(cfg)
    return engine.run()


def run_rung4_batch(
    *,
    generations: int = 25,
    obstruction_log_path: Path | None = None,
    negative_constraints: list[str] | None = None,
    output_dir: Path | None = None,
    candidates_dir: Path | None = None,
    seed: int = 104,
    batch_id: int = 2,
    mode: Literal["exploratory", "constrained"] = "constrained",
) -> EvolutionRunResult:
    """Run a bounded Rung 4 open-discovery evolutionary batch (max 25 generations).

    Reads negative constraints from `obstruction_log_path` (defaulting to
    `curriculum_memory/obstruction_log.jsonl`), merges any extra `negative_constraints`,
    evolves across Tracks A, B, and C, and emits promising Euler-anchored reductions and
    frontier barrier profiles into `contracts/candidates/`.
    """
    if not (1 <= generations <= MAX_GENERATIONS_PER_BATCH):
        raise ValueError(
            f"Rung 4 batch generations must be in 1..{MAX_GENERATIONS_PER_BATCH} (got {generations})"
        )
    cfg = EvolutionConfig(
        rung=4,
        generations=generations,
        population_size=12,
        elite_count=5,
        seed=seed + batch_id * 17,
        precision_dps=120,
        cert_dps=500,
        max_emit=9,
        mode=mode,
        verify_emitted_500dps=True,
        output_dir=output_dir or candidates_dir,
        obstruction_log_path=obstruction_log_path or DEFAULT_OBSTRUCTION_LOG,
    )
    engine = EvolutionEngine(cfg)
    if negative_constraints:
        for c in negative_constraints:
            if c not in engine.negative_constraints:
                engine.negative_constraints.append(c)
    return engine.run()


if __name__ == "__main__":
    res = run_rung1_calibration()
    print(f"Rung 1 calibration completed: {res.generations_run} generations, best_margin={res.best_margin:.4f}")
    for path, cand in zip(res.emitted_candidate_paths, res.emitted_candidates):
        print(f"  - {cand.candidate_id} [{cand.track} / {cand.target}] margin={cand.fitness.margin:.4f} -> {path}")
