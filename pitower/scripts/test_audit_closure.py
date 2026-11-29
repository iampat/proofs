"""Fast unit and contract tests for Gate 5 transitive constant-closure audit (`audit_axioms.lean`).

Verifies:
1. Structural & metaprogramming invariants of `collectTransitiveConsts` / `collectTransitiveConstsAux`
   (walking BOTH `cinfo.type` and `cinfo.value?`, deduplicating via `Std.HashSet Name`, and
   resolving defining modules via `env.getModuleIdxFor?`).
2. Completeness of Clean-Room Ban Rules C1 (`NoShortcutPi`), C2 (`HolonomyAndZetaNoFourierPiSq`),
   C3 (`PntFree`), and C3b (`NoShortcutHermiteLindemannLog`), including on-disk declaration
   existence for all mandatory roots across `PiTower/Verified/*.lean`.
3. Built-in positive-control assertions (`transcendental_pi` -> `Lindemann`,
   `irrational_pi_beukers` -> `hasSum_zeta_two`) and reference-model BFS closure simulation
   (testing `.type` vs `.value?` traps, defining-module prefix matching, memoized `verifiedClean`
   equivalence, and mandatory vs staged root semantics).
4. Exact stdout contract compatibility between `audit_axioms.lean` and `verify_round_integrity.py`
   (`GATE5_VERIFIED_*` and `[GATE 5 PASS]`).
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

import pytest

SCRIPTS_DIR = Path(__file__).resolve().parent
PITOWER_DIR = SCRIPTS_DIR.parent
AUDIT_LEAN_PATH = SCRIPTS_DIR / "audit_axioms.lean"
VERIFY_PY_PATH = SCRIPTS_DIR / "verify_round_integrity.py"
VERIFIED_DIR = PITOWER_DIR / "formal_lean" / "PiTower" / "Verified"


@pytest.fixture(scope="module")
def audit_lean_source() -> str:
    assert AUDIT_LEAN_PATH.is_file(), f"Missing {AUDIT_LEAN_PATH}"
    return AUDIT_LEAN_PATH.read_text(encoding="utf-8")


def _extract_lean_name_list(source: str, def_name: str) -> list[str]:
    """Extract backtick-prefixed Lean `Name` literals from `private def <def_name> : List Name := [...]`."""
    pattern = re.compile(
        rf"private\s+def\s+{re.escape(def_name)}\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]",
        re.DOTALL,
    )
    match = pattern.search(source)
    assert match is not None, f"Could not find `private def {def_name} : List Name` in audit_axioms.lean"
    body = match.group(1)
    return re.findall(r"`([A-Za-z0-9_.']+)", body)


def test_collect_transitive_consts_walks_both_type_and_value(audit_lean_source: str) -> None:
    """Ensure `collectTransitiveConsts` walks `cinfo.type`, `cinfo.value?`, AND `.thmInfo v => v.value`."""
    assert "private def collectTransitiveConsts " in audit_lean_source
    assert "private def collectTransitiveConstsAux " in audit_lean_source
    assert "cinfo.type.getUsedConstants" in audit_lean_source
    assert "cinfo.value?.map Expr.getUsedConstants" in audit_lean_source
    assert "| .thmInfo v =>" in audit_lean_source
    assert "v.value.getUsedConstants" in audit_lean_source
    assert "Std.HashSet Name" in audit_lean_source
    assert "env.getModuleIdxFor?" in audit_lean_source
    assert "env.header.moduleNames" in audit_lean_source


def test_rule_c1_no_shortcut_pi_configuration(audit_lean_source: str) -> None:
    """Verify Rule C1 banned constants, module prefixes, mandatory roots, and staged roots."""
    c1_consts = set(_extract_lean_name_list(audit_lean_source, "c1BannedConstPrefixes"))
    c1_mods = set(_extract_lean_name_list(audit_lean_source, "c1BannedModPrefixes"))
    c1_mandatory = _extract_lean_name_list(audit_lean_source, "c1MandatoryRoots")
    c1_staged = set(_extract_lean_name_list(audit_lean_source, "c1StagedRoots"))

    for req_const in (
        "Real.irrational_pi",
        "irrational_pi",
        "PiTower.transcendental_pi",
        "PiTower.PiTranscendental.transcendental_pi",
        "PiTower.Defs.transcendental_pi",
    ):
        assert req_const in c1_consts, f"C1 missing banned constant `{req_const}`"

    for req_mod in (
        "Mathlib.Analysis.Real.Pi.Irrational",
        "Mathlib.NumberTheory.Transcendental.Lindemann",
    ):
        assert req_mod in c1_mods, f"C1 missing banned module prefix `{req_mod}`"

    expected_c1_mandatory = [
        "PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality",
        "PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi",
        "PiTower.BeukersZetaTwoIrrationality.irrational_pi_sq_beukers",
        "PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers",
        "PiTower.BeukersZetaTwoIrrationality.beukers_pi_sq_irrationality_measure_lt_22",
        "PiTower.EffectivePiAndLogTwoMeasures.beukers_pi_irrationality_measure_lt_44",
        "PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_434_div_10_pi",
        "PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_44_pi",
        "PiTower.EffectivePiAndLogTwoMeasures.not_liouville_pi",
        "PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_pi",
    ]
    for root in expected_c1_mandatory:
        assert root in c1_mandatory, f"C1 missing mandatory root `{root}`"

    assert "PiTower.WeakPntClassicalMeasures.not_liouvilleWith_24_pi" in c1_staged


def test_rule_c2_no_fourier_pi_sq_configuration(audit_lean_source: str) -> None:
    """Verify Rule C2 banned `hasSum_zeta_two` constants and mandatory roots."""
    c2_consts = set(_extract_lean_name_list(audit_lean_source, "c2BannedConstPrefixes"))
    c2_mandatory = _extract_lean_name_list(audit_lean_source, "c2MandatoryRoots")

    for req_const in (
        "hasSum_zeta_two",
        "Real.hasSum_zeta_two",
        "Complex.hasSum_zeta_two",
    ):
        assert req_const in c2_consts, f"C2 missing banned constant `{req_const}`"

    expected_c2_mandatory = [
        "PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality",
        "PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi",
        "PiTower.BeukersZetaTwoIrrationality.beukers_irrational_zeta_two",
        "PiTower.BeukersZetaTwoIrrationality.beukers_zeta_two_irrationality_measure_lt_22",
        "PiTower.BeukersZetaThreeIrrationality.beukers_irrational_zeta_three",
        "PiTower.BeukersZetaThreeIrrationality.beukers_zeta_three_irrationality_measure_lt_29",
        "PiTower.RiemannZetaThreeAndDstepMeasure.apery_riemannZeta_three_ne_rat",
        "PiTower.RiemannZetaThreeAndDstepMeasure.apery_irrational_re_riemannZeta_three",
    ]
    for root in expected_c2_mandatory:
        assert root in c2_mandatory, f"C2 missing mandatory root `{root}`"


def test_rule_c3_pnt_free_and_hermite_log_ban_configuration(audit_lean_source: str) -> None:
    """Verify Rule C3 PNT-free module bans, all 14+ PNT-free mandatory roots, and HermiteLindemann log ban."""
    c3_mods = set(_extract_lean_name_list(audit_lean_source, "c3BannedModPrefixes"))
    c3_mandatory = _extract_lean_name_list(audit_lean_source, "c3MandatoryRoots")
    c3_staged = set(_extract_lean_name_list(audit_lean_source, "c3StagedRoots"))

    for req_mod in (
        "Mathlib.NumberTheory.LSeries.WeakPNT",
        "Mathlib.NumberTheory.LSeries.WienerIkehara",
        "Mathlib.NumberTheory.LSeries.PrimesInAP",
    ):
        assert req_mod in c3_mods, f"C3 missing banned module prefix `{req_mod}`"

    assert len(c3_mandatory) >= 14
    required_c3_roots = [
        "PiTower.ChebyshevSubThreeLcm.lcmUpto_mul_50_pow_le",
        "PiTower.BeukersZetaTwoIrrationality.beukers_irrational_zeta_two",
        "PiTower.BeukersZetaTwoIrrationality.beukers_zeta_two_irrationality_measure_lt_22",
        "PiTower.BeukersZetaTwoIrrationality.irrational_pi_sq_beukers",
        "PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers",
        "PiTower.BeukersZetaTwoIrrationality.beukers_pi_sq_irrationality_measure_lt_22",
        "PiTower.BeukersZetaThreeIrrationality.beukers_irrational_zeta_three",
        "PiTower.BeukersZetaThreeIrrationality.beukers_zeta_three_irrationality_measure_lt_29",
        "PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality",
        "PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi",
        "PiTower.EffectivePiAndLogTwoMeasures.beukers_irrational_log_two",
        "PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_53_div_10_log_two",
        "PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_434_div_10_pi",
        "PiTower.RiemannZetaThreeAndDstepMeasure.apery_riemannZeta_three_ne_rat",
        "PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_re_riemannZeta_three",
    ]
    for root in required_c3_roots:
        assert root in c3_mandatory, f"C3 missing PNT-free mandatory root `{root}`"

    assert "PiTower.ZudilinNonInjectiveAndLogThree.hankel_not_rat_log_three" in c3_staged

    log_consts = set(_extract_lean_name_list(audit_lean_source, "logBannedHermiteConstPrefixes"))
    log_mods = set(_extract_lean_name_list(audit_lean_source, "logBannedHermiteModPrefixes"))
    log_mandatory = set(_extract_lean_name_list(audit_lean_source, "logMandatoryRoots"))
    log_staged = set(_extract_lean_name_list(audit_lean_source, "logStagedRoots"))

    assert "HermiteLindemann" in log_consts
    assert "PiTower.HermiteLindemann" in log_consts
    assert "PiTower.Verified.HermiteLindemann" in log_mods
    assert "PiTower.EffectivePiAndLogTwoMeasures.beukers_irrational_log_two" in log_mandatory
    assert "PiTower.ZudilinNonInjectiveAndLogThree.hankel_not_rat_log_three" in log_staged


def test_all_mandatory_roots_exist_in_verified_lean_files(audit_lean_source: str) -> None:
    """Verify every mandatory root across C1, C2, C3, C3b, and C4 corresponds to a real theorem in Verified/."""
    all_mandatory = set()
    for list_name in (
        "c1MandatoryRoots",
        "c2MandatoryRoots",
        "c3MandatoryRoots",
        "logMandatoryRoots",
        "c4MandatoryRoots",
    ):
        all_mandatory.update(_extract_lean_name_list(audit_lean_source, list_name))

    assert len(all_mandatory) >= 20
    for full_name in sorted(all_mandatory):
        parts = full_name.split(".")
        assert len(parts) == 3 and parts[0] == "PiTower", f"Unexpected root format: {full_name}"
        mod_stem, decl_short = parts[1], parts[2]
        lean_file = VERIFIED_DIR / f"{mod_stem}.lean"
        assert lean_file.is_file(), f"Missing Verified module file {lean_file} for mandatory root {full_name}"
        content = lean_file.read_text(encoding="utf-8")
        decl_re = re.compile(rf"^\s*(?:theorem|def|lemma)\s+{re.escape(decl_short)}\b", re.MULTILINE)
        assert decl_re.search(content) is not None, (
            f"Mandatory root `{full_name}` (`{decl_short}`) not found in {lean_file}"
        )


def test_rule_c4_unconditional_type_free_of_conjectures_configuration(audit_lean_source: str) -> None:
    """Verify Rule C4 type-only walker, banned open conjectures, mandatory roots, and Positive Control #4."""
    assert "private def collectTypeTransitiveConsts " in audit_lean_source
    assert "private def collectTypeTransitiveConstsAux " in audit_lean_source
    assert "((env.find? root).map (·.type.getUsedConstants)).getD #[]" in audit_lean_source
    assert "private def verifyTypeCleanRoomRule " in audit_lean_source

    c4_consts = set(_extract_lean_name_list(audit_lean_source, "c4BannedConstPrefixes"))
    c4_mandatory = set(_extract_lean_name_list(audit_lean_source, "c4MandatoryRoots"))
    c4_staged = set(_extract_lean_name_list(audit_lean_source, "c4StagedRoots"))

    for req_conjecture in (
        "PiTower.SchanuelConjecture",
        "PiTower.SchanuelImpliesTet4.SchanuelProp",
        "PiTower.FiveExponentialsTheorem.FiveExponentialsStatement",
        "PiTower.FrozenRound5.T_R5_five_exponentials",
        "PiTower.FiveExpReductionAndObstruction.NormalizedFiveExpProp",
        "PiTower.ZeroEstimateGaGm3TwoVar.GaGm3ZeroEstimateOnScaleStatement",
        "PiTower.FourExponentialsConjecture",
        "PiTower.CoupledComplexTowerRank4.Schanuel4Prop",
        "PiTower.RealSuperRootBarrier.RealSchanuel",
        "PiTower.MoonshotFourExpAndTowerReductions.StrongFourExponentialsFullProp",
        "PiTower.MoonshotFourExpAndTowerReductions.RealSchanuelProp",
        "PiTower.MoonshotRationalTowerGaloisAndBounds.SchanuelOnAlgebraicLine",
        "PiTower.GaGm3BigradedHilbertAndDescent.GaGm3JetRankOnScaleStatement",
        "PiTower.NesterenkoTheoremProp",
    ):
        assert req_conjecture in c4_consts, f"C4 missing banned conjecture `{req_conjecture}`"

    for list_name in ("c1MandatoryRoots", "c2MandatoryRoots", "c3MandatoryRoots", "logMandatoryRoots"):
        for r in _extract_lean_name_list(audit_lean_source, list_name):
            assert r in c4_mandatory, f"C4 missing mandatory root `{r}` from `{list_name}`"

    for extra_root in (
        "PiTower.PiTowerTrdegTwo.two_le_trdeg_piTowerSet",
        "PiTower.PiTowerTrdegTwo.pi_tower_exists_algebraicIndependent",
        "PiTower.BarrierModelsSatisfyAil.t4_2_barrier_full_transcendence_suite",
        "PiTower.AsymmetricGelfondAndBarrierLw.gelfond_criterion_asymmetric",
    ):
        assert extra_root in c4_mandatory, f"C4 missing required mandatory root `{extra_root}`"

    assert "PiTower.LaurentAnisotropicCeiling.free_tower_height_matrix_det_ne_zero" in (
        c4_mandatory | c4_staged
    )


def test_positive_controls_present_and_wired_in_run_audit(audit_lean_source: str) -> None:
    """Verify internal positive controls for C1, C2, C3, and C4 are wired in `runAudit`."""
    assert "private def runClosurePositiveControls (env : Environment)" in audit_lean_source
    assert "private def isUniversallyCleanConst (env : Environment)" in audit_lean_source
    assert "let mut ruleEqualsUniv : Bool := true" in audit_lean_source
    assert "`PiTower.transcendental_pi" in audit_lean_source
    assert "`PiTower.PiTranscendental.transcendental_pi" in audit_lean_source
    assert "`PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers" in audit_lean_source
    assert "`PiTower.FiveExponentialsTheorem.pi_three_value_of_fiveExponentials" in audit_lean_source
    assert "`PiTower.FiveExponentialsTheorem.FiveExponentialsStatement" in audit_lean_source
    assert "isBannedLindemannMod env c && isBannedC1 env c" in audit_lean_source
    assert "isBannedC2 env c" in audit_lean_source
    assert "isBannedC4 env c" in audit_lean_source

    # Verify all rules and positive controls execute before `[GATE 5 PASS]`
    pass_idx = audit_lean_source.index('IO.println s!"[GATE 5 PASS]')
    for call_snippet in (
        'verifyCleanRoomRule env "Rule C1 (NoShortcutPi)"',
        'verifyCleanRoomRule env "Rule C2 (HolonomyAndZetaNoFourierPiSq)"',
        'verifyCleanRoomRule env "Rule C3 (PntFree)"',
        'verifyCleanRoomRule env "Rule C3b (NoShortcutHermiteLindemannLog)"',
        'verifyTypeCleanRoomRule env "Rule C4 (UnconditionalTypeFreeOfConjectures)"',
        "runClosurePositiveControls env",
    ):
        call_idx = audit_lean_source.index(call_snippet)
        assert call_idx < pass_idx, f"`{call_snippet}` must run before `[GATE 5 PASS]`"


def test_gate5_stdout_contract_compatibility_with_gate6(audit_lean_source: str) -> None:
    """Ensure all stdout markers parsed by `verify_round_integrity.py` remain 100% intact."""
    verify_py_source = VERIFY_PY_PATH.read_text(encoding="utf-8")
    required_markers = [
        "[GATE 5 PASS]",
        "GATE5_VERIFIED_PROVED_IDS_JSON=",
        "GATE5_VERIFIED_WITNESSES_JSON=",
        "GATE5_VERIFIED_R4_PROVED_IDS_JSON=",
        "GATE5_VERIFIED_R4_WITNESSES_JSON=",
    ]
    for marker in required_markers:
        assert marker in audit_lean_source, f"Missing required stdout marker `{marker}` in audit_axioms.lean"
        if marker.startswith("GATE5_"):
            assert marker in verify_py_source, f"Expected `{marker}` in verify_round_integrity.py"


# --- Reference-Model Simulation of `collectTransitiveConstsAux` & `verifyCleanRoomRule` ---


@dataclass
class MockConstInfo:
    name: str
    defining_module: str
    kind: str = "thm"  # "thm", "defn", "induct", "ctor", "opaque", "axiom"
    type_consts: list[str] = field(default_factory=list)
    value_consts: list[str] | None = None
    induct_ctors: list[str] = field(default_factory=list)
    rec_rule_consts: list[str] = field(default_factory=list)


class MockLeanEnv:
    def __init__(self, decls: list[MockConstInfo]) -> None:
        self.decls: dict[str, MockConstInfo] = {d.name: d for d in decls}

    def contains(self, name: str) -> bool:
        return name in self.decls

    def collect_transitive_consts_aux(
        self, root: str, already_clean: set[str] | None = None
    ) -> set[str]:
        clean = already_clean or set()
        visited: set[str] = set()
        worklist: list[str] = [root]
        while worklist:
            c = worklist.pop()
            if c not in visited and c not in clean:
                visited.add(c)
                cinfo = self.decls.get(c)
                if cinfo is not None:
                    worklist.extend(cinfo.type_consts)
                    if cinfo.value_consts is not None:
                        worklist.extend(cinfo.value_consts)
                    worklist.extend(cinfo.induct_ctors)
                    worklist.extend(cinfo.rec_rule_consts)
        return visited

    def collect_type_transitive_consts_aux(
        self, root: str, already_clean: set[str] | None = None
    ) -> set[str]:
        """Reference model of `collectTypeTransitiveConstsAux`:
        Starts strictly from `root`'s `.type` and traverses `.type` + `.value` on `defn`/`opaque`/`induct`/etc.,
        while NEVER traversing `.thmInfo` proof values (`value_consts` when `kind == "thm"`).
        """
        clean = already_clean or set()
        visited: set[str] = set()
        root_info = self.decls.get(root)
        worklist: list[str] = list(root_info.type_consts) if root_info is not None else []
        while worklist:
            c = worklist.pop()
            if c not in visited and c not in clean:
                visited.add(c)
                cinfo = self.decls.get(c)
                if cinfo is not None:
                    worklist.extend(cinfo.type_consts)
                    if cinfo.kind != "thm" and cinfo.value_consts is not None:
                        worklist.extend(cinfo.value_consts)
                    worklist.extend(cinfo.induct_ctors)
                    worklist.extend(cinfo.rec_rule_consts)
        return visited

    def verify_type_clean_room_rule(
        self,
        rule_name: str,
        is_banned_fn,
        mandatory_roots: list[str],
        staged_roots: list[str],
    ) -> None:
        type_clean: set[str] = set()
        for root in mandatory_roots:
            if not self.contains(root):
                raise RuntimeError(
                    f"[GATE 5 FAIL] {rule_name}: mandatory root declaration `{root}` not found"
                )
            delta = self.collect_type_transitive_consts_aux(root, type_clean)
            for c in delta:
                if is_banned_fn(self, c):
                    cinfo = self.decls.get(c)
                    mod = cinfo.defining_module if cinfo else ""
                    raise RuntimeError(
                        f"[GATE 5 FAIL] {rule_name} VIOLATION: mandatory root `{root}` "
                        f"statement type transitively depends on banned conjecture `{c}` (defined in `{mod}`)"
                    )
            type_clean.update(delta)
        for root in staged_roots:
            if self.contains(root):
                delta = self.collect_type_transitive_consts_aux(root, type_clean)
                for c in delta:
                    if is_banned_fn(self, c):
                        cinfo = self.decls.get(c)
                        mod = cinfo.defining_module if cinfo else ""
                        raise RuntimeError(
                            f"[GATE 5 FAIL] {rule_name} VIOLATION: staged root `{root}` "
                            f"statement type transitively depends on banned conjecture `{c}` (defined in `{mod}`)"
                        )
                type_clean.update(delta)

    def verify_clean_room_rule(
        self,
        rule_name: str,
        is_banned_fn,
        mandatory_roots: list[str],
        staged_roots: list[str],
    ) -> None:
        verified_clean: set[str] = set()
        for root in mandatory_roots:
            if not self.contains(root):
                raise RuntimeError(
                    f"[GATE 5 FAIL] {rule_name}: mandatory root declaration `{root}` not found"
                )
            delta = self.collect_transitive_consts_aux(root, verified_clean)
            for c in delta:
                if is_banned_fn(self, c):
                    cinfo = self.decls.get(c)
                    mod = cinfo.defining_module if cinfo else ""
                    raise RuntimeError(
                        f"[GATE 5 FAIL] {rule_name} VIOLATION: mandatory root `{root}` "
                        f"transitively depends on banned constant `{c}` (defined in `{mod}`)"
                    )
            verified_clean.update(delta)
        for root in staged_roots:
            if self.contains(root):
                delta = self.collect_transitive_consts_aux(root, verified_clean)
                for c in delta:
                    if is_banned_fn(self, c):
                        cinfo = self.decls.get(c)
                        mod = cinfo.defining_module if cinfo else ""
                        raise RuntimeError(
                            f"[GATE 5 FAIL] {rule_name} VIOLATION: staged root `{root}` "
                            f"transitively depends on banned constant `{c}` (defined in `{mod}`)"
                        )
                verified_clean.update(delta)


def test_closure_walker_catches_both_type_and_value_and_memoization_is_exact() -> None:
    """Verify `.type` vs `.value?` traversal, defining-module prefix bans, and memoized `verifiedClean`."""
    env = MockLeanEnv(
        [
            MockConstInfo(
                name="PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi",
                defining_module="PiTower.Verified.PiHankelHolonomyIrrationality",
                type_consts=["Irrational", "Real.pi"],
                value_consts=["PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality", "ChebyshevSubThreeLcm.lcm_bound"],
            ),
            MockConstInfo(
                name="PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality",
                defining_module="PiTower.Verified.PiHankelHolonomyIrrationality",
                type_consts=["PiMomentIntegrality"],
                value_consts=["Real.pi", "ChebyshevSubThreeLcm.lcm_bound"],
            ),
            MockConstInfo(
                name="ChebyshevSubThreeLcm.lcm_bound",
                defining_module="PiTower.Verified.ChebyshevSubThreeLcm",
                type_consts=["Nat.lcm"],
                value_consts=["Nat.choose"],
            ),
            MockConstInfo(
                name="PiTower.transcendental_pi",
                defining_module="PiTower.Verified.PiTranscendental",
                type_consts=["Transcendental", "Real.pi"],
                value_consts=["LindemannWeierstrass.exp_polynomial_approx"],
            ),
            MockConstInfo(
                name="LindemannWeierstrass.exp_polynomial_approx",
                defining_module="Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart",
                type_consts=["Complex.exp"],
                value_consts=[],
            ),
            MockConstInfo(
                name="PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers",
                defining_module="PiTower.Verified.BeukersZetaTwoIrrationality",
                type_consts=["Irrational", "Real.pi"],
                value_consts=["PiTower.BeukersZetaTwoIrrationality.zetaTwo_eq_pi_sq_div_six"],
            ),
            MockConstInfo(
                name="PiTower.BeukersZetaTwoIrrationality.zetaTwo_eq_pi_sq_div_six",
                defining_module="PiTower.Verified.BeukersZetaTwoIrrationality",
                type_consts=["Real.pi"],
                value_consts=["hasSum_zeta_two"],
            ),
            MockConstInfo(
                name="hasSum_zeta_two",
                defining_module="Mathlib.NumberTheory.ZetaValues",
                type_consts=["HasSum", "Real.pi"],
                value_consts=[],
            ),
        ]
    )

    def is_banned_c1(e: MockLeanEnv, c: str) -> bool:
        if c in {"Real.irrational_pi", "PiTower.transcendental_pi"}:
            return True
        info = e.decls.get(c)
        if info and (
            info.defining_module.startswith("Mathlib.Analysis.Real.Pi.Irrational")
            or info.defining_module.startswith("Mathlib.NumberTheory.Transcendental.Lindemann")
        ):
            return True
        return False

    def is_banned_c2(_e: MockLeanEnv, c: str) -> bool:
        return c in {"hasSum_zeta_two", "Real.hasSum_zeta_two", "Complex.hasSum_zeta_two"}

    # Clean mandatory roots + absent staged root pass C1 and C2
    env.verify_clean_room_rule(
        "Rule C1",
        is_banned_c1,
        [
            "PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality",
            "PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi",
            "PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers",
        ],
        ["PiTower.WeakPntClassicalMeasures.not_liouvilleWith_24_pi"],
    )
    env.verify_clean_room_rule(
        "Rule C2",
        is_banned_c2,
        [
            "PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality",
            "PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi",
        ],
        [],
    )

    # Positive control 1: `PiTower.transcendental_pi` MUST trigger C1 via Lindemann module prefix
    with pytest.raises(RuntimeError, match="Rule C1 VIOLATION"):
        env.verify_clean_room_rule("Rule C1", is_banned_c1, ["PiTower.transcendental_pi"], [])

    # Positive control 2: `irrational_pi_beukers` MUST trigger C2 via `.value?` -> `hasSum_zeta_two`
    with pytest.raises(RuntimeError, match="Rule C2 VIOLATION.*hasSum_zeta_two"):
        env.verify_clean_room_rule(
            "Rule C2",
            is_banned_c2,
            ["PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers"],
            [],
        )

    # Staged root automatically audited as soon as it enters `env`
    env.decls["PiTower.WeakPntClassicalMeasures.not_liouvilleWith_24_pi"] = MockConstInfo(
        name="PiTower.WeakPntClassicalMeasures.not_liouvilleWith_24_pi",
        defining_module="PiTower.Verified.WeakPntClassicalMeasures",
        type_consts=["Real.pi"],
        value_consts=["LindemannWeierstrass.exp_polynomial_approx"],
    )
    with pytest.raises(RuntimeError, match="Rule C1 VIOLATION: staged root"):
        env.verify_clean_room_rule(
            "Rule C1",
            is_banned_c1,
            ["PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi"],
            ["PiTower.WeakPntClassicalMeasures.not_liouvilleWith_24_pi"],
        )


def test_rule_c4_catches_direct_and_wrapper_def_laundering_but_allows_by_cases_in_proof() -> None:
    """Verify Rule C4 detects conditional `Prop`s directly in `.type` OR laundered through a wrapper
    `def MyHyp : Prop := FiveExponentialsStatement`, while NEVER falsely flagging an unconditional
    theorem whose proof uses `by_cases h : FiveExponentialsStatement`.
    """
    banned_c4 = {
        "PiTower.SchanuelConjecture",
        "PiTower.FiveExponentialsTheorem.FiveExponentialsStatement",
        "PiTower.FourExponentialsConjecture",
    }

    def is_banned_c4(_e: MockLeanEnv, c: str) -> bool:
        return c in banned_c4

    env = MockLeanEnv(
        [
            MockConstInfo(
                name="PiTower.FiveExponentialsTheorem.FiveExponentialsStatement",
                defining_module="PiTower.Verified.FiveExponentialsTheorem",
                kind="defn",
                type_consts=["Prop"],
                value_consts=["LinearIndependent", "Transcendental", "Complex.exp"],
            ),
            # Positive Control #4: conditional theorem directly assuming `FiveExponentialsStatement` in `.type`
            MockConstInfo(
                name="PiTower.FiveExponentialsTheorem.pi_three_value_of_fiveExponentials",
                defining_module="PiTower.Verified.FiveExponentialsTheorem",
                kind="thm",
                type_consts=[
                    "PiTower.FiveExponentialsTheorem.FiveExponentialsStatement",
                    "Transcendental",
                    "Real.pi",
                ],
                value_consts=["irrational_pi"],
            ),
            # Wrapper `def` attempting to launder `FiveExponentialsStatement` inside `.value`
            MockConstInfo(
                name="PiTower.FakeModule.MyLaunderedHyp",
                defining_module="PiTower.Verified.FakeModule",
                kind="defn",
                type_consts=["Prop"],
                value_consts=["PiTower.FiveExponentialsTheorem.FiveExponentialsStatement"],
            ),
            # Theorem whose `.type` uses `MyLaunderedHyp`
            MockConstInfo(
                name="PiTower.FakeModule.thm_with_laundered_def_hyp",
                defining_module="PiTower.Verified.FakeModule",
                kind="thm",
                type_consts=["PiTower.FakeModule.MyLaunderedHyp", "Transcendental", "Real.pi"],
                value_consts=[],
            ),
            # Helper theorem whose proof uses `by_cases h : FiveExponentialsStatement`
            MockConstInfo(
                name="PiTower.FakeModule.helper_thm_using_by_cases",
                defining_module="PiTower.Verified.FakeModule",
                kind="thm",
                type_consts=["Irrational", "Real.pi"],
                value_consts=["Classical.em", "PiTower.FiveExponentialsTheorem.FiveExponentialsStatement"],
            ),
            # Unconditional theorem whose proof uses `by_cases h : FiveExponentialsStatement` and calls `helper_thm_using_by_cases`
            MockConstInfo(
                name="PiTower.FakeModule.unconditional_thm_with_by_cases_in_proof",
                defining_module="PiTower.Verified.FakeModule",
                kind="thm",
                type_consts=["Irrational", "Real.pi"],
                value_consts=[
                    "Classical.byCases",
                    "PiTower.FiveExponentialsTheorem.FiveExponentialsStatement",
                    "PiTower.FakeModule.helper_thm_using_by_cases",
                ],
            ),
        ]
    )

    # 1. Direct conditional hypothesis in `.type` MUST be caught (Positive Control #4)
    pc4_closure = env.collect_type_transitive_consts_aux(
        "PiTower.FiveExponentialsTheorem.pi_three_value_of_fiveExponentials"
    )
    assert "PiTower.FiveExponentialsTheorem.FiveExponentialsStatement" in pc4_closure
    with pytest.raises(RuntimeError, match="Rule C4 VIOLATION.*FiveExponentialsStatement"):
        env.verify_type_clean_room_rule(
            "Rule C4",
            is_banned_c4,
            ["PiTower.FiveExponentialsTheorem.pi_three_value_of_fiveExponentials"],
            [],
        )

    # 2. Wrapper-`def` laundering (`def MyLaunderedHyp : Prop := FiveExponentialsStatement`) MUST be caught
    laundered_closure = env.collect_type_transitive_consts_aux(
        "PiTower.FakeModule.thm_with_laundered_def_hyp"
    )
    assert "PiTower.FakeModule.MyLaunderedHyp" in laundered_closure
    assert "PiTower.FiveExponentialsTheorem.FiveExponentialsStatement" in laundered_closure
    with pytest.raises(RuntimeError, match="Rule C4 VIOLATION.*FiveExponentialsStatement"):
        env.verify_type_clean_room_rule(
            "Rule C4",
            is_banned_c4,
            ["PiTower.FakeModule.thm_with_laundered_def_hyp"],
            [],
        )

    # 3. `by_cases h : FiveExponentialsStatement` inside `.thmInfo` proof terms MUST NOT be falsely flagged
    uncond_type_closure = env.collect_type_transitive_consts_aux(
        "PiTower.FakeModule.unconditional_thm_with_by_cases_in_proof"
    )
    assert "PiTower.FiveExponentialsTheorem.FiveExponentialsStatement" not in uncond_type_closure
    env.verify_type_clean_room_rule(
        "Rule C4",
        is_banned_c4,
        [
            "PiTower.FakeModule.helper_thm_using_by_cases",
            "PiTower.FakeModule.unconditional_thm_with_by_cases_in_proof",
        ],
        [],
    )
