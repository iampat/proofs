"""PiTower evolutionary witness-search engine (`witness_search/`).

Implements an AlphaEvolve-style neuro-symbolic search engine over:
- Track A: Auxiliary-function / Padé / Siegel-lemma Diophantine squeezes
- Track B: Minimal algebraic-independence & transcendental reductions weaker than Schanuel
- Track C: Sublinear fractional-part, continued-fraction, and modular-logarithmic bounds

All search tracks enforce the mandatory pi-ness guardrail (`exp(i*pi) + 1 = 0`)
and start explicitly from the counter-assumption `tetration(pi, k) = N in Z`.
"""

from __future__ import annotations

from importlib import import_module
from typing import Any

_EXPORTS: dict[str, tuple[str, str]] = {
    "FitnessEvaluation": ("witness_search.evaluator", "FitnessEvaluation"),
    "PadeApproximantResult": ("witness_search.evaluator", "PadeApproximantResult"),
    "PiTowerConstants": ("witness_search.evaluator", "PiTowerConstants"),
    "SiegelSolution": ("witness_search.evaluator", "SiegelSolution"),
    "compute_margin": ("witness_search.evaluator", "compute_margin"),
    "compute_pi_tower_constants": ("witness_search.evaluator", "compute_pi_tower_constants"),
    "evaluate_auxiliary_squeeze": ("witness_search.evaluator", "evaluate_auxiliary_squeeze"),
    "pade_approximant_exp": ("witness_search.evaluator", "pade_approximant_exp"),
    "pade_approximant_series": ("witness_search.evaluator", "pade_approximant_series"),
    "pslq_integer_relation": ("witness_search.evaluator", "pslq_integer_relation"),
    "siegel_lemma_solve": ("witness_search.evaluator", "siegel_lemma_solve"),
    "verify_inequalities_iv": ("witness_search.evaluator", "verify_inequalities_iv"),
    "verify_non_vanishing_iv": ("witness_search.evaluator", "verify_non_vanishing_iv"),
    "TrackAGenome": ("witness_search.tracks", "TrackAGenome"),
    "TrackBGenome": ("witness_search.tracks", "TrackBGenome"),
    "TrackCGenome": ("witness_search.tracks", "TrackCGenome"),
    "evaluate_track_a": ("witness_search.tracks", "evaluate_track_a"),
    "evaluate_track_b": ("witness_search.tracks", "evaluate_track_b"),
    "evaluate_track_c": ("witness_search.tracks", "evaluate_track_c"),
    "mutate_track_a": ("witness_search.tracks", "mutate_track_a"),
    "mutate_track_b": ("witness_search.tracks", "mutate_track_b"),
    "mutate_track_c": ("witness_search.tracks", "mutate_track_c"),
    "seed_rung1_genomes": ("witness_search.tracks", "seed_rung1_genomes"),
    "seed_rung4_exploratory_genomes": ("witness_search.tracks", "seed_rung4_exploratory_genomes"),
    "seed_rung4_genomes": ("witness_search.tracks", "seed_rung4_genomes"),
    "EvolutionConfig": ("witness_search.evolver", "EvolutionConfig"),
    "EvolutionEngine": ("witness_search.evolver", "EvolutionEngine"),
    "EvolutionRunResult": ("witness_search.evolver", "EvolutionRunResult"),
    "GenerationStats": ("witness_search.evolver", "GenerationStats"),
    "run_rung1_calibration": ("witness_search.evolver", "run_rung1_calibration"),
    "run_rung4_batch": ("witness_search.evolver", "run_rung4_batch"),
    "run_rung4_exploratory_batch": ("witness_search.evolver", "run_rung4_exploratory_batch"),
    "MapElitesProgramPool": ("witness_search.program_pool", "MapElitesProgramPool"),
    "ProgramEntry": ("witness_search.program_pool", "ProgramEntry"),
    "KernelExecutionResult": ("witness_search.program_pool", "KernelExecutionResult"),
    "classify_complexity_tier": ("witness_search.program_pool", "classify_complexity_tier"),
    "execute_kernel_program": ("witness_search.program_pool", "execute_kernel_program"),
    "validate_kernel_ast": ("witness_search.program_pool", "validate_kernel_ast"),
    "ASTSynthesisResult": ("witness_search.ast_synthesizer", "ASTSynthesisResult"),
    "KernelGenome": ("witness_search.ast_synthesizer", "KernelGenome"),
    "SynthesizerContext": ("witness_search.ast_synthesizer", "SynthesizerContext"),
    "load_synthesizer_context": ("witness_search.ast_synthesizer", "load_synthesizer_context"),
    "run_rung7_batch1_exploratory": ("witness_search.ast_synthesizer", "run_rung7_batch1_exploratory"),
    "run_rung7_batch2_constrained": ("witness_search.ast_synthesizer", "run_rung7_batch2_constrained"),
    "run_rung8_track_v_moonshot": ("witness_search.ast_synthesizer", "run_rung8_track_v_moonshot"),
    "synthesize_and_evaluate_kernel": ("witness_search.ast_synthesizer", "synthesize_and_evaluate_kernel"),
    "transform_kernel_source_ast": ("witness_search.ast_synthesizer", "transform_kernel_source_ast"),
}

__all__ = sorted(_EXPORTS.keys())


def __getattr__(name: str) -> Any:
    if name in _EXPORTS:
        mod_name, attr_name = _EXPORTS[name]
        mod = import_module(mod_name)
        return getattr(mod, attr_name)
    raise AttributeError(f"module 'witness_search' has no attribute {name!r}")
