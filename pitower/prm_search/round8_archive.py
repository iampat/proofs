"""Round 8 MAP-Elites stepping-stone archive and fast (<5s) Bucket 0/1/2 scorer.

Separates:
- Bucket 0 (Reject): syntax/type errors, forbidden tokens/axioms, failed base-2/3
  negative controls, or exact duplicates.
- Bucket 1 (Stepping-Stone Archive): mechanically verified Lean Staging lemmas,
  partial backward reductions, or valid Python/analytic probes capped at
  `MAX_PER_CELL = 3` entries per `(target, niche)` cell for cross-niche sampling.
- Bucket 2 (Promote Candidate): verified backward reductions directly implying a
  target or separating lemmas that hold at the target and fail at a named decoy.
"""

from __future__ import annotations

import hashlib
import json
import random
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable, Literal

import mpmath as mp
from pydantic import BaseModel, Field

from scripts.fast_staging_check import check_lean_source

PITOWER_DIR = Path(__file__).resolve().parent.parent
SWARM_DIR = PITOWER_DIR / "curriculum_memory" / "round8_swarm"
ARCHIVE_PATH = SWARM_DIR / "archive.jsonl"
EVAL_LOG_PATH = SWARM_DIR / "eval_log.jsonl"

MAX_PER_CELL = 3

TrackLiteral = Literal["A_tet4_pi", "B_cousins"]
TargetLiteral = Literal[
    "tet4_pi",
    "t2_irrational",
    "pi_pow_pi_irrational",
    "two_pow_two_sqrt2_irrational",
]
NicheLiteral = Literal[
    "N1_backward_reduction",
    "N2_deriv_pinning",
    "N3_integral_functional",
    "N4_diophantine_cousin",
    "N5_hybrid_transcendence",
    "N6_recombination",
]
KindLiteral = Literal["lean_staging", "python_probe", "conjecture_note"]


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def content_fingerprint(text: str) -> str:
    normalized = " ".join(text.split())
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()[:16]


class ArchiveEntry(BaseModel):
    schema_version: str = "8.0"
    entry_id: str
    wave: int = Field(ge=0)
    worker_model: str
    track: TrackLiteral
    target: TargetLiteral
    niche: NicheLiteral
    kind: KindLiteral
    title: str
    bucket: Literal[0, 1, 2]
    score: float = 0.0
    fingerprint: str
    decoy_broken: list[str] = Field(default_factory=list)
    controls_passed: bool = True
    lean_verified: bool = False
    lean_theorems: list[str] = Field(default_factory=list)
    artifact_path: str = ""
    parent_ids: list[str] = Field(default_factory=list)
    notes: str = ""
    recorded_at: str = Field(default_factory=utc_now_iso)


def compute_super_root4(n_val: int, dps: int = 50) -> mp.mpf:
    """Compute the unique real x > 1 with x^(x^(x^x)) = n_val to `dps` digits."""
    with mp.workdps(dps):
        target = mp.mpf(n_val)
        lo, hi = mp.mpf("1.0001"), mp.mpf("2.5")
        while hi ** (hi ** (hi ** hi)) < target:
            hi *= mp.mpf("1.2")
        for _ in range(dps * 4):
            mid = (lo + hi) / 2
            val = mid ** (mid ** (mid ** mid))
            if val < target:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2


def evaluate_python_decoy_probe(
    predicate_fn: Callable[[mp.mpf, mp.mpf], bool],
    *,
    dps: int = 50,
) -> dict[str, Any]:
    """Run a boolean/separating predicate `predicate_fn(base, exp_scale)` across A5/A6 controls.

    Semantics: `predicate_fn(base, exp_scale)` returns True when the candidate property
    holds for `(base, z -> exp(exp_scale * z))`. A valid separating lemma for `pi` MUST:
    - hold at `(pi, 1.0)`
    - NOT fire falsely at integer negative controls `(2, 1.0)` and `(3, 1.0)` (if it claims non-integrality)
    - break (return False) at super-roots `t_2`, `t_3`, `t_10` or the isotropic holomorphic
      rescaling `(t_10, pi / t_10)` where `E_alpha(i * t_10) = -1` and `^4_{E_alpha}(t_10) = 10`.
    """
    with mp.workdps(dps):
        pi_val = mp.pi
        e_val = mp.e
        t2 = compute_super_root4(2, dps=dps)
        t3 = compute_super_root4(3, dps=dps)
        t10 = compute_super_root4(10, dps=dps)

        points: dict[str, tuple[mp.mpf, mp.mpf]] = {
            "pi_standard": (pi_val, mp.mpf(1)),
            "e_standard": (e_val, mp.mpf(1)),
            "base_2": (mp.mpf(2), mp.mpf(1)),
            "base_3": (mp.mpf(3), mp.mpf(1)),
            "E_alpha_base4": (mp.mpf(4), pi_val / mp.mpf(4)),
            "t_2": (t2, mp.mpf(1)),
            "t_3": (t3, mp.mpf(1)),
            "t_10": (t10, mp.mpf(1)),
            "E_alpha_t10": (t10, pi_val / t10),
        }
        outcomes: dict[str, bool] = {}
        errors: dict[str, str] = {}
        for label, (b, alpha) in points.items():
            try:
                outcomes[label] = bool(predicate_fn(b, alpha))
            except Exception as exc:
                outcomes[label] = False
                errors[label] = repr(exc)

    holds_at_pi = outcomes.get("pi_standard", False)
    false_on_int_control = (
        outcomes.get("base_2", False)
        or outcomes.get("base_3", False)
        or outcomes.get("E_alpha_base4", False)
    )
    decoys_broken = [
        lbl for lbl in ("t_2", "t_3", "t_10", "E_alpha_t10") if not outcomes.get(lbl, True)
    ]

    if not holds_at_pi or false_on_int_control or errors:
        bucket = 0
        score = -1.0
    elif "E_alpha_t10" in decoys_broken and len(decoys_broken) >= 3:
        bucket = 2
        score = 10.0 + float(len(decoys_broken))
    elif decoys_broken:
        bucket = 1
        score = 2.0 + float(len(decoys_broken))
    else:
        # Holds everywhere except integer bases (or holds at all decoys) -> weak stepping stone at best
        bucket = 1
        score = 0.5

    return {
        "bucket": bucket,
        "score": score,
        "holds_at_pi": holds_at_pi,
        "controls_passed": holds_at_pi and not false_on_int_control and not errors,
        "decoys_broken": decoys_broken,
        "outcomes": outcomes,
        "errors": errors,
    }


def evaluate_lean_staging_candidate(
    source: str,
    *,
    entry_id: str,
    wave: int,
    worker_model: str,
    track: TrackLiteral,
    target: TargetLiteral,
    niche: NicheLiteral,
    title: str,
    artifact_path: str = "",
    parent_ids: list[str] | None = None,
    promote_claim: bool = False,
    decoy_broken: list[str] | None = None,
    timeout_seconds: int = 60,
) -> tuple[ArchiveEntry, dict[str, Any]]:
    """Verify a Lean Staging candidate with `fast_staging_check` and assign Bucket 0/1/2."""
    check = check_lean_source(source, timeout_seconds=timeout_seconds)
    fp = content_fingerprint(source)
    theorems = list(check.get("theorems", []))
    ok = bool(check.get("ok")) and len(theorems) > 0

    if not ok:
        reason = check.get("stage", "failed")
        if check.get("ok") and not theorems:
            reason = "no_public_theorems"
        entry = ArchiveEntry(
            entry_id=entry_id,
            wave=wave,
            worker_model=worker_model,
            track=track,
            target=target,
            niche=niche,
            kind="lean_staging",
            title=title,
            bucket=0,
            score=-1.0,
            fingerprint=fp,
            decoy_broken=[],
            controls_passed=False,
            lean_verified=False,
            lean_theorems=theorems,
            artifact_path=artifact_path,
            parent_ids=parent_ids or [],
            notes=f"Rejected at {reason}: {(check.get('stderr') or check.get('stdout') or '')[:300]}".strip(),
        )
        return entry, check

    broken = list(decoy_broken or [])
    is_promotion = promote_claim or (len(broken) > 0)
    bucket: Literal[1, 2] = 2 if is_promotion else 1
    score = (10.0 if bucket == 2 else 3.0) + 0.5 * min(len(theorems), 6) + 2.0 * len(broken)

    entry = ArchiveEntry(
        entry_id=entry_id,
        wave=wave,
        worker_model=worker_model,
        track=track,
        target=target,
        niche=niche,
        kind="lean_staging",
        title=title,
        bucket=bucket,
        score=score,
        fingerprint=fp,
        decoy_broken=broken,
        controls_passed=True,
        lean_verified=True,
        lean_theorems=theorems,
        artifact_path=artifact_path,
        parent_ids=parent_ids or [],
        notes=f"Fast-checked in {check.get('elapsed_ms')} ms with clean axioms ({len(theorems)} theorem(s)).",
    )
    return entry, check


class Round8Archive:
    """Niche-capped Quality-Diversity (MAP-Elites) archive persisted as JSONL."""

    def __init__(
        self,
        archive_path: Path = ARCHIVE_PATH,
        eval_log_path: Path = EVAL_LOG_PATH,
        max_per_cell: int = MAX_PER_CELL,
    ) -> None:
        self.archive_path = archive_path
        self.eval_log_path = eval_log_path
        self.max_per_cell = max_per_cell

    def load_archive(self) -> list[ArchiveEntry]:
        if not self.archive_path.is_file():
            return []
        entries: list[ArchiveEntry] = []
        for line in self.archive_path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line:
                entries.append(ArchiveEntry.model_validate_json(line))
        return entries

    def _save_archive(self, entries: list[ArchiveEntry]) -> None:
        self.archive_path.parent.mkdir(parents=True, exist_ok=True)
        with self.archive_path.open("w", encoding="utf-8") as fh:
            for e in entries:
                fh.write(json.dumps(e.model_dump(), sort_keys=True, allow_nan=False) + "\n")

    def _append_eval_log(self, entry: ArchiveEntry) -> None:
        self.eval_log_path.parent.mkdir(parents=True, exist_ok=True)
        with self.eval_log_path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(entry.model_dump(), sort_keys=True, allow_nan=False) + "\n")

    def ingest(self, entry: ArchiveEntry) -> dict[str, Any]:
        """Log entry and insert into the niche-capped MAP-Elites archive if Bucket 1 or 2."""
        current = self.load_archive()
        existing_fps = {e.fingerprint for e in current}
        if entry.bucket > 0 and entry.fingerprint in existing_fps:
            dup = entry.model_copy(
                update={"bucket": 0, "score": -1.0, "notes": f"Duplicate fingerprint {entry.fingerprint}"}
            )
            self._append_eval_log(dup)
            return {"accepted": False, "reason": "duplicate", "bucket": 0, "evicted": []}

        self._append_eval_log(entry)
        if entry.bucket == 0:
            return {"accepted": False, "reason": "bucket_0_reject", "bucket": 0, "evicted": []}

        cell_key = (entry.target, entry.niche)
        cell_entries = [e for e in current if (e.target, e.niche) == cell_key]
        other_entries = [e for e in current if (e.target, e.niche) != cell_key]
        cell_entries.append(entry)

        # Keep all Bucket 2 entries, plus top Bucket 1 entries up to `max_per_cell`.
        b2 = [e for e in cell_entries if e.bucket == 2]
        b1 = sorted(
            [e for e in cell_entries if e.bucket == 1],
            key=lambda e: (e.score, e.wave, e.entry_id),
            reverse=True,
        )
        slots_for_b1 = max(0, self.max_per_cell - len(b2))
        kept_b1 = b1[:slots_for_b1]
        evicted = [e.entry_id for e in b1[slots_for_b1:]]

        updated = other_entries + b2 + kept_b1
        self._save_archive(updated)
        accepted = entry.entry_id not in evicted
        return {
            "accepted": accepted,
            "reason": "archived" if accepted else "evicted_by_cell_cap",
            "bucket": entry.bucket,
            "evicted": evicted,
        }

    def sample_worker_context(
        self,
        *,
        target: TargetLiteral,
        niche: NicheLiteral,
        seed: int = 0,
        max_frontier: int = 2,
        max_cross: int = 2,
    ) -> dict[str, list[dict[str, Any]]]:
        """Sample a small, diverse context slice (frontier + cross-niche stepping stones)."""
        rng = random.Random(seed)
        entries = self.load_archive()
        frontier_pool = [
            e for e in entries if e.target == target and (e.niche == "N1_backward_reduction" or e.bucket == 2)
        ]
        frontier_pool.sort(key=lambda e: (e.bucket, e.score, e.wave), reverse=True)
        frontier = frontier_pool[:max_frontier]
        frontier_ids = {e.entry_id for e in frontier}

        cross_pool = [
            e for e in entries if e.entry_id not in frontier_ids and (e.niche != niche or e.target != target)
        ]
        rng.shuffle(cross_pool)
        cross = cross_pool[:max_cross]

        def _compact(e: ArchiveEntry) -> dict[str, Any]:
            return {
                "entry_id": e.entry_id,
                "target": e.target,
                "niche": e.niche,
                "bucket": e.bucket,
                "title": e.title,
                "lean_theorems": e.lean_theorems,
                "decoy_broken": e.decoy_broken,
                "artifact_path": e.artifact_path,
                "notes": e.notes,
            }

        return {
            "frontier": [_compact(e) for e in frontier],
            "cross_niche": [_compact(e) for e in cross],
        }
