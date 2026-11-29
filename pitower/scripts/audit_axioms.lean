import Lean
import Lean.Replay

/-!
# Gate 5: Hardened Lean Environment, Kernel Replay, Axiom & Frozen Manifest Audit (`scripts/audit_axioms.lean`)

Executed from `pitower/formal_lean/` via:
  `lake env lean ../scripts/audit_axioms.lean`

Hardened invariants checked inside the compiled Lean `Environment`:
1. **Exact Disk-to-Environment Module Whitelist:**
   - Every `.lean` file on disk in `PiTower/Verified/` is transitively imported by `PiTower.lean`.
   - Every loaded module in `env.header.moduleNames` MUST belong either to a whitelisted external
     dependency root (`Init`, `Std`, `Lean`, `Lake`, `Batteries`, `Mathlib`, `Aesop`, `Qq`,
     `ProofWidgets`, `ImportGraph`, `LeanSearchClient`, `Plausible`, `Cli`) OR be exact `` `PiTower ``
     OR be in the exact case-sensitive set of `PiTower.Verified.<Stem>` modules on disk (blocking
     `PiTower.Staging`, `PiTower.staging` APFS case-folding, `PiTower.Helper`, and guillemet imports).
2. **Zero Metaprogramming Imports & Safe-Declaration-Only Kind Check in `Verified/`:**
   - No `PiTower.Verified.*` module may directly import `Lean`, `Lean.*`, `Lake`, or `Lake.*`.
   - No `PiTower.Verified.*` constant may be `.axiomInfo`, `.opaqueInfo`, `.quotInfo`, or non-`.safe`.
3. **Module-Indexed `collectAxioms` + Full In-Process C++ Kernel Replay (`Lean.Kernel.Environment.replay`):**
   - Enumerating declarations **by module** (`env.const2ModIdx`) across all `PiTower.Verified.*`
     modules (`auditedCount > 0`), every declaration uses ONLY standard axioms
     `[propext, Classical.choice, Quot.sound]`.
   - Every constant in `PiTower` and `PiTower.Verified.*` is extracted and **replayed from scratch**
     through Lean's C++ kernel (`Lean.Kernel.Environment.replay`) onto a clean `baseEnv` containing
     ONLY external Mathlib/Std imports, catching any `run_cmd` / `addDeclCore ... (doCheck := false)`
     or circular self-reference bypass locally in seconds.
4. **Canonical O1 & O3 Manifest Verification (when `../contracts/frozen_round3.json` exists):**
   - `PiTower.Verified.FrozenRound3` imports ONLY `Init`/`Std`/`Batteries`/`Mathlib` (zero `PiTower.*`).
   - Every non-`staged_freeze` Lean target `<tid>` has exact `PiTower.FrozenRound3.T_<tid> : Prop`
     (`defnInfo`) defined in `PiTower.Verified.FrozenRound3`.
   - Every `status == "proved"` Lean target `<tid>` has exact `PiTower.FrozenRound3.frozen_<tid>`
     (`thmInfo`) defined in `PiTower.Verified.FrozenRound3Check` whose type is `Kernel.isDefEq`
     to `PiTower.FrozenRound3.T_<tid>`, and `FrozenRound3Check` defines no constants outside that
     exact `proved` set (+ compiler auxiliary children).
   - Every `o3_witnesses` entry `<wname>` has exact `PiTower.FrozenRound3.<wname> : Prop`
     (`defnInfo`) in `PiTower.Verified.FrozenRound3`, and if `status == "proved"`, exact
     `PiTower.O3Witnesses.o3_<wname>` (`thmInfo`) in `PiTower.Verified.O3Witnesses` whose type is
     `Kernel.isDefEq` to `PiTower.FrozenRound3.<wname>`.
-/

open Lean

instance : MonadEnv (ReaderT Environment Id) where
  getEnv := read
  modifyEnv _ := pure ()

private def collectDeclAxioms (env : Environment) (declName : Name) : Array Name :=
  Id.run <| ReaderT.run (Lean.collectAxioms declName) env

/-- Single-pass $O(|V| + |E|)$ axiom reachability walk across all `roots` sharing one `visited` set
    (mathematically identical to `⋃ d ∈ roots, Lean.collectAxioms d`, avoiding 2,200x re-traversals of Mathlib). -/
private def collectAxiomsUnion (env : Environment) (roots : Array Name) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut axioms : Array Name := #[]
  let mut worklist : Array Name := roots
  while _ : worklist.size > 0 do
    let c := worklist.back!
    worklist := worklist.pop
    if !visited.contains c then
      visited := visited.insert c
      match env.find? c with
      | some (.axiomInfo _) => axioms := axioms.push c
      | some (.defnInfo v) =>
        worklist := v.type.getUsedConstants.foldl Array.push worklist
        worklist := v.value.getUsedConstants.foldl Array.push worklist
      | some (.thmInfo v) =>
        worklist := v.type.getUsedConstants.foldl Array.push worklist
        worklist := v.value.getUsedConstants.foldl Array.push worklist
      | some (.opaqueInfo v) =>
        worklist := v.type.getUsedConstants.foldl Array.push worklist
        worklist := v.value.getUsedConstants.foldl Array.push worklist
      | some (.quotInfo _) => pure ()
      | some (.ctorInfo v) =>
        worklist := v.type.getUsedConstants.foldl Array.push worklist
      | some (.recInfo v) =>
        worklist := v.type.getUsedConstants.foldl Array.push worklist
      | some (.inductInfo v) =>
        worklist := v.type.getUsedConstants.foldl Array.push worklist
        for ctor in v.ctors do
          worklist := worklist.push ctor
      | none => pure ()
  return axioms

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def externalDepRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Batteries, `Mathlib, `Aesop, `Qq, `ProofWidgets,
   `ImportGraph, `LeanSearchClient, `Plausible, `Cli]

private def hasPrefixOrEq (root modName : Name) : Bool :=
  modName == root || root.isPrefixOf modName

private def isAllowedExternalMod (modName : Name) : Bool :=
  externalDepRoots.any (fun r => hasPrefixOrEq r modName)

private def isAllowedDirectImportForFrozen (modName : Name) : Bool :=
  [`Init, `Std, `Batteries, `Mathlib].any (fun r => hasPrefixOrEq r modName)

private def isForbiddenMetaImport (modName : Name) : Bool :=
  hasPrefixOrEq `Lean modName || hasPrefixOrEq `Lake modName

/-- True when `declName` is a compiler-generated child helper of an allowed parent declaration `parent`. -/
private def isCompilerAuxChildOf (allowedParents : Std.HashSet Name) (declName : Name) : Bool :=
  let rec go : Name → Nat → Bool
    | .anonymous, _ => false
    | _, 0 => false
    | .str p s, fuel + 1 =>
      if (s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_") && allowedParents.contains p then
        true
      else
        go p fuel
    | .num p _, fuel + 1 => go p fuel
  go declName 16

/-- True when `declName` is a standard Lean elaborator/compiler runtime helper of a safe parent
    declaration (`<Ind>.ctorIdx._impl` for inductive types or `<fn>._unsafe_rec` for well-founded
    recursive definitions). Such helpers are excluded from kernel replay and cannot be referenced
    by any safe definition or theorem in the C++ kernel. -/
private def isAllowedCompilerNonSafeHelper (env : Environment) (declName : Name) : Bool :=
  match declName with
  | .str (.str indName "ctorIdx") "_impl" =>
    match env.find? indName with
    | some (.inductInfo _) => true
    | _ => false
  | .str fnName "_unsafe_rec" =>
    match env.find? fnName with
    | some (.defnInfo pVal) => pVal.safety == .safe
    | _ => false
  | _ => false

/-- Look up the defining module name for `declName` via `env.getModuleIdxFor?`
    (with fallback to `env.const2ModIdx`). -/
private def getDefiningModule? (env : Environment) (declName : Name) : Option Name :=
  match env.getModuleIdxFor? declName <|> env.const2ModIdx[declName]? with
  | some modIdx => env.header.moduleNames[modIdx.toNat]?
  | none => none

/-- True when `declName` is defined in a module matching any prefix in `modPrefixes`. -/
private def isDefinedInModPrefix (env : Environment) (modPrefixes : List Name) (declName : Name) : Bool :=
  match getDefiningModule? env declName with
  | some mName => modPrefixes.any (fun p => hasPrefixOrEq p mName)
  | none => false

/-- True when `declName` equals or has a prefix in `constPrefixes`. -/
private def hasConstPrefixOrEq (constPrefixes : List Name) (declName : Name) : Bool :=
  constPrefixes.any (fun p => hasPrefixOrEq p declName)

/-- Memoized / fast BFS transitive constant-closure walker (`collectTransitiveConstsAux`).
    Walks BOTH `cinfo.type` and `cinfo.value?` (plus `.opaqueInfo` values, `.inductInfo`
    constructors, and `.recInfo` rules), skipping any constant already in `alreadyClean`
    and deduplicating with `Std.HashSet Name`. -/
private def collectTransitiveConstsAux (env : Environment) (root : Name)
    (alreadyClean : Std.HashSet Name := {}) : Std.HashSet Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut worklist : Array Name := #[root]
  while _ : worklist.size > 0 do
    let c := worklist.back!
    worklist := worklist.pop
    if !visited.contains c && !alreadyClean.contains c then
      visited := visited.insert c
      if let some cinfo := env.find? c then
        worklist := cinfo.type.getUsedConstants.foldl Array.push worklist
        for dep in (cinfo.value?.map Expr.getUsedConstants).getD #[] do
          worklist := worklist.push dep
        match cinfo with
        | .thmInfo v =>
          -- In Lean 4.36+, `ConstantInfo.value?` returns `none` on `.thmInfo`,
          -- so we MUST also walk `v.value` on `.thmInfo` to traverse theorem proof bodies!
          worklist := v.value.getUsedConstants.foldl Array.push worklist
        | .opaqueInfo v =>
          worklist := v.value.getUsedConstants.foldl Array.push worklist
        | .inductInfo v =>
          for ctor in v.ctors do
            worklist := worklist.push ctor
        | .recInfo v =>
          for rule in v.rules do
            worklist := rule.rhs.getUsedConstants.foldl Array.push worklist
        | _ => pure ()
  return visited

/-- Full transitive constant-closure walker (`collectTransitiveConsts`) from `root`
    across BOTH `cinfo.type` and `cinfo.value?`. -/
private def collectTransitiveConsts (env : Environment) (root : Name) : Std.HashSet Name :=
  collectTransitiveConstsAux env root {}

/-- Statement/type-only transitive constant-closure walker (`collectTypeTransitiveConstsAux`).
    Starts strictly from `(env.find? root) |>.map (·.type.getUsedConstants)` (NEVER traversing
    `root`'s proof `.thmInfo v => v.value`) and for every constant `c` reached from `.type`,
    walks `.type` and `.value?` on `.defnInfo` / `.inductInfo` / `.ctorInfo` / `.opaqueInfo` /
    `.axiomInfo` / `.recInfo` (catching wrapper `def` laundering) while never traversing
    `.thmInfo` proof terms (so `by_cases` on a conjecture inside a proof is never falsely flagged). -/
private def collectTypeTransitiveConstsAux (env : Environment) (root : Name)
    (alreadyClean : Std.HashSet Name := {}) : Std.HashSet Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut worklist : Array Name :=
    ((env.find? root).map (·.type.getUsedConstants)).getD #[]
  while _ : worklist.size > 0 do
    let c := worklist.back!
    worklist := worklist.pop
    if !visited.contains c && !alreadyClean.contains c then
      visited := visited.insert c
      if let some cinfo := env.find? c then
        worklist := cinfo.type.getUsedConstants.foldl Array.push worklist
        match cinfo with
        | .defnInfo v =>
          for dep in (cinfo.value?.map Expr.getUsedConstants).getD (v.value.getUsedConstants) do
            worklist := worklist.push dep
        | .opaqueInfo v =>
          worklist := v.value.getUsedConstants.foldl Array.push worklist
        | .inductInfo v =>
          for ctor in v.ctors do
            worklist := worklist.push ctor
        | .ctorInfo _ | .axiomInfo _ | .quotInfo _ =>
          for dep in (cinfo.value?.map Expr.getUsedConstants).getD #[] do
            worklist := worklist.push dep
        | .recInfo v =>
          for rule in v.rules do
            worklist := rule.rhs.getUsedConstants.foldl Array.push worklist
        | .thmInfo _ =>
          -- Do NOT traverse `.thmInfo` proof bodies (`v.value`).
          pure ()
  return visited

/-- Statement/type-only transitive constant-closure walker (`collectTypeTransitiveConsts`) from
    `root`'s `.type` across all reachable statement/definition types and definition values. -/
private def collectTypeTransitiveConsts (env : Environment) (root : Name) : Std.HashSet Name :=
  collectTypeTransitiveConstsAux env root {}

/-! ### Clean-Room Transitive Constant-Closure Ban Rules (`C1`, `C2`, `C3`) -/

private def c1BannedConstPrefixes : List Name :=
  [`Real.irrational_pi,
   `irrational_pi,
   `PiTower.transcendental_pi,
   `PiTower.PiTranscendental.transcendental_pi,
   `PiTower.Defs.transcendental_pi,
   `PiTower.transcendental_pi_of_hermite_lindemann,
   `PiTower.HermiteLindemann.transcendental_pi_of_hermite_lindemann,
   `LindemannWeierstrass]

private def c1BannedModPrefixes : List Name :=
  [`Mathlib.Analysis.Real.Pi.Irrational,
   `Mathlib.NumberTheory.Transcendental.Lindemann,
   `PiTower.Verified.PiTranscendental,
   `PiTower.Verified.HermiteLindemann]

/-- Rule C1 (`NoShortcutPi`): bans `Real.irrational_pi`, `transcendental_pi`,
    `Mathlib.Analysis.Real.Pi.Irrational.*`, and `Mathlib.NumberTheory.Transcendental.Lindemann.*`. -/
private def isBannedC1 (env : Environment) (declName : Name) : Bool :=
  hasConstPrefixOrEq c1BannedConstPrefixes declName ||
    isDefinedInModPrefix env c1BannedModPrefixes declName

private def isBannedLindemannMod (env : Environment) (declName : Name) : Bool :=
  isDefinedInModPrefix env [`Mathlib.NumberTheory.Transcendental.Lindemann] declName

private def c1MandatoryRoots : List Name :=
  [`PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality,
   `PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi,
   `PiTower.BeukersZetaTwoIrrationality.irrational_pi_sq_beukers,
   `PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers,
   `PiTower.BeukersZetaTwoIrrationality.beukers_pi_sq_irrationality_measure_lt_22,
   `PiTower.EffectivePiAndLogTwoMeasures.beukers_pi_irrationality_measure_lt_44,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_434_div_10_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_44_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouville_pi,
   `PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_pi,
   `PiTower.MatsuokaFourierFreeBasel.hasSum_zeta_two_matsuoka,
   `PiTower.MatsuokaFourierFreeBasel.matsuoka_beukers_irrational_pi_sq,
   `PiTower.MatsuokaFourierFreeBasel.matsuoka_not_liouvilleWith_434_div_10_pi,
   `PiTower.MatsuokaFourierFreeBasel.irrational_pi_mul_sqrt_pos_rat,
   `PiTower.SzzbPiMeasurePntFree.szzb_irrational_pi,
   `PiTower.SzzbPiMeasurePntFree.szzb_straight_not_liouvilleWith_22_pi,
   `PiTower.SzzbPiMeasurePntFree.szzb_not_liouvilleWith_11_pi,
   `PiTower.WeakPntSzzbAndPrimeWindow.szzb_weakPnt_not_liouvilleWith_86_div_10_pi,
   `PiTower.CdtKoebeRankTwoPi.two_pow_half_mul_koebeQuadCoeff,
   `PiTower.CdtKoebeRankTwoPi.koebeConformalL_eq_neg_two_log_sin_pi_div_eight,
   `PiTower.CdtKoebeRankTwoPi.koebePenaltyAlpha_eq_neg_two_log_tan_pi_div_sixteen,
   `PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_lt_564_div_25_hanson_298,
   `PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_in_15084_to_15086,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_exp_int,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_exp_rat,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_log_pos_nat,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_log_rat,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_eq,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzA_div_two_pow_den_dvd_lcmUpto,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zz_prime_window_not_dvd_den_div_two_pow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.exists_zz_cleared_form_multiWindow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_ne_zero_frequently,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zudilin_zz_two_two_three_stage1_master_package,
   `PiTower.SzzbAndHansonPntFreeSharp.szzb_pntFree_not_liouvilleWith_107_div_10_pi,
   `PiTower.SzzbAndHansonPntFreeSharp.lcmUpto_mul_25_pow_le_74_pow,
   `PiTower.SzzbAndHansonPntFreeSharp.szzb_pntFree_not_liouvilleWith_105_div_10_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_8_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_15_div_2_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_711_div_100_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_1421_div_200_pi,
   `PiTower.CdtKoebeRankTwoHankel.splitTaylorMat_det,
   `PiTower.CdtKoebeRankTwoHankel.frequently_splitTaylorMat_koebe_det_ne_zero,
   `PiTower.CdtKoebeRankTwoHankel.complex_log_one_sub_one_sub_I,
   `PiTower.RukhadzeHataLogTwoMeasure.not_liouvilleWith_41_div_10_log_two,
   `PiTower.RukhadzeHataLogTwoMeasure.not_liouvilleWith_81_div_20_log_two,
   `PiTower.RamanujanDarbouxUniqueness.ramanujan_darboux_iff,
   `PiTower.RamanujanDarbouxUniqueness.unique_principal_invariant_prime_ideal,
   `PiTower.RamanujanDarbouxUniqueness.o3_cusp_curve_invariant,
   `PiTower.CdtKoebeArcsineAndPadeNormality.hankel_koebeQuadCoeff_zero_det,
   `PiTower.CdtKoebeArcsineAndPadeNormality.hankel_koebeQuadLogCoeff_det_pos,
   `PiTower.CdtKoebeArcsineAndPadeNormality.splitTaylorMat_koebe_det_ne_zero,
   `PiTower.CdtKoebeArcsineAndPadeNormality.koebe_pade_vanishing_order_le,
   `PiTower.CdtKoebeArcsineAndPadeNormality.o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_pi,
   `PiTower.HataZetaTwoPrimeWindowMeasure.rv_not_liouvilleWith_28_div_5_zetaTwo,
   `PiTower.HataZetaTwoPrimeWindowMeasure.rv_not_liouvilleWith_28_div_5_pi_sq,
   `PiTower.HataZetaTwoPrimeWindowMeasure.rv_not_liouvilleWith_56_div_5_pi,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.rz_pntFree_not_liouvilleWith_52_div_7_log_two,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.not_liouvilleWith_39_div_10_log_two,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.not_liouvilleWith_74_div_19_log_two,
   `PiTower.RamanujanHomogeneousInvariantPrimes.exists_mem_QR_of_invariant_prime,
   `PiTower.RamanujanHomogeneousInvariantPrimes.delta_mem_of_homogeneous_invariant_prime,
   `PiTower.RamanujanHomogeneousInvariantPrimes.o3_infinite_nonhomogeneous_invariant_primes]

private def c1StagedRoots : List Name :=
  [`PiTower.WeakPntClassicalMeasures.not_liouvilleWith_24_pi]

private def c2BannedConstPrefixes : List Name :=
  [`hasSum_zeta_two,
   `Real.hasSum_zeta_two,
   `Complex.hasSum_zeta_two,
   `hasSum_zeta_two_mul,
   `PiTower.BeukersZetaTwoIrrationality.zetaTwo_eq_pi_sq_div_six]

/-- Rule C2 (`HolonomyAndZetaNoFourierPiSq`): bans `hasSum_zeta_two` / `Real.hasSum_zeta_two` /
    `Complex.hasSum_zeta_two` from holonomy `π` and pure `ζ(2)` / `ζ(3)` proofs. -/
private def isBannedC2 (_env : Environment) (declName : Name) : Bool :=
  hasConstPrefixOrEq c2BannedConstPrefixes declName

private def c2MandatoryRoots : List Name :=
  [`PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality,
   `PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi,
   `PiTower.BeukersZetaTwoIrrationality.beukers_irrational_zeta_two,
   `PiTower.BeukersZetaTwoIrrationality.beukers_zeta_two_irrationality_measure_lt_22,
   `PiTower.BeukersZetaThreeIrrationality.beukers_irrational_zeta_three,
   `PiTower.BeukersZetaThreeIrrationality.beukers_zeta_three_irrationality_measure_lt_29,
   `PiTower.RiemannZetaThreeAndDstepMeasure.apery_riemannZeta_three_ne_rat,
   `PiTower.RiemannZetaThreeAndDstepMeasure.apery_irrational_re_riemannZeta_three,
   `PiTower.MatsuokaFourierFreeBasel.hasSum_zeta_two_matsuoka,
   `PiTower.MatsuokaFourierFreeBasel.matsuoka_beukers_irrational_pi_sq,
   `PiTower.MatsuokaFourierFreeBasel.matsuoka_not_liouvilleWith_434_div_10_pi,
   `PiTower.MatsuokaFourierFreeBasel.irrational_pi_mul_sqrt_pos_rat,
   `PiTower.SzzbPiMeasurePntFree.szzb_irrational_pi,
   `PiTower.SzzbPiMeasurePntFree.szzb_straight_not_liouvilleWith_22_pi,
   `PiTower.SzzbPiMeasurePntFree.szzb_not_liouvilleWith_11_pi,
   `PiTower.WeakPntSzzbAndPrimeWindow.szzb_weakPnt_not_liouvilleWith_86_div_10_pi,
   `PiTower.CdtKoebeRankTwoPi.two_pow_half_mul_koebeQuadCoeff,
   `PiTower.CdtKoebeRankTwoPi.koebeConformalL_eq_neg_two_log_sin_pi_div_eight,
   `PiTower.CdtKoebeRankTwoPi.koebePenaltyAlpha_eq_neg_two_log_tan_pi_div_sixteen,
   `PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_lt_564_div_25_hanson_298,
   `PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_in_15084_to_15086,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_eq,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzA_div_two_pow_den_dvd_lcmUpto,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zz_prime_window_not_dvd_den_div_two_pow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.exists_zz_cleared_form_multiWindow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_ne_zero_frequently,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zudilin_zz_two_two_three_stage1_master_package,
   `PiTower.SzzbAndHansonPntFreeSharp.szzb_pntFree_not_liouvilleWith_107_div_10_pi,
   `PiTower.SzzbAndHansonPntFreeSharp.lcmUpto_mul_25_pow_le_74_pow,
   `PiTower.SzzbAndHansonPntFreeSharp.szzb_pntFree_not_liouvilleWith_105_div_10_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_8_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_15_div_2_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_711_div_100_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_1421_div_200_pi,
   `PiTower.CdtKoebeRankTwoHankel.splitTaylorMat_det,
   `PiTower.CdtKoebeRankTwoHankel.frequently_splitTaylorMat_koebe_det_ne_zero,
   `PiTower.CdtKoebeRankTwoHankel.complex_log_one_sub_one_sub_I,
   `PiTower.RukhadzeHataLogTwoMeasure.not_liouvilleWith_41_div_10_log_two,
   `PiTower.RukhadzeHataLogTwoMeasure.not_liouvilleWith_81_div_20_log_two,
   `PiTower.RamanujanDarbouxUniqueness.ramanujan_darboux_iff,
   `PiTower.RamanujanDarbouxUniqueness.unique_principal_invariant_prime_ideal,
   `PiTower.RamanujanDarbouxUniqueness.o3_cusp_curve_invariant,
   `PiTower.CdtKoebeArcsineAndPadeNormality.hankel_koebeQuadCoeff_zero_det,
   `PiTower.CdtKoebeArcsineAndPadeNormality.hankel_koebeQuadLogCoeff_det_pos,
   `PiTower.CdtKoebeArcsineAndPadeNormality.splitTaylorMat_koebe_det_ne_zero,
   `PiTower.CdtKoebeArcsineAndPadeNormality.koebe_pade_vanishing_order_le,
   `PiTower.CdtKoebeArcsineAndPadeNormality.o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_pi,
   `PiTower.HataZetaTwoPrimeWindowMeasure.rv_not_liouvilleWith_28_div_5_zetaTwo,
   `PiTower.HataZetaTwoPrimeWindowMeasure.rv_not_liouvilleWith_28_div_5_pi_sq,
   `PiTower.HataZetaTwoPrimeWindowMeasure.rv_not_liouvilleWith_56_div_5_pi,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.rz_pntFree_not_liouvilleWith_52_div_7_log_two,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.not_liouvilleWith_39_div_10_log_two,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.not_liouvilleWith_74_div_19_log_two,
   `PiTower.RamanujanHomogeneousInvariantPrimes.exists_mem_QR_of_invariant_prime,
   `PiTower.RamanujanHomogeneousInvariantPrimes.delta_mem_of_homogeneous_invariant_prime,
   `PiTower.RamanujanHomogeneousInvariantPrimes.o3_infinite_nonhomogeneous_invariant_primes]

private def c2StagedRoots : List Name :=
  [`PiTower.ZudilinNonInjectiveAndLogThree.hankel_not_rat_log_three]

private def c3BannedConstPrefixes : List Name :=
  [`Nat.tendsto_log_lcmUpto_div_atTop,
   `WeakPNT,
   `WienerIkehara]

private def c3BannedModPrefixes : List Name :=
  [`Mathlib.NumberTheory.LSeries.WeakPNT,
   `Mathlib.NumberTheory.LSeries.WienerIkehara,
   `Mathlib.NumberTheory.LSeries.PrimesInAP,
   `PiTower.Verified.WeakPntClassicalMeasures,
   `PiTower.Verified.WeakPntSzzbAndPrimeWindow]

/-- Rule C3 (`PntFree`): bans any constant defined in `Mathlib.NumberTheory.LSeries.WeakPNT`,
    `Mathlib.NumberTheory.LSeries.WienerIkehara`, or `Mathlib.NumberTheory.LSeries.PrimesInAP`. -/
private def isBannedC3 (env : Environment) (declName : Name) : Bool :=
  hasConstPrefixOrEq c3BannedConstPrefixes declName ||
    isDefinedInModPrefix env c3BannedModPrefixes declName

private def c3MandatoryRoots : List Name :=
  [`PiTower.ChebyshevSubThreeLcm.lcmUpto_mul_50_pow_le,
   `PiTower.ChebyshevSubThreeLcm.chebyshev_sub_three_master_package,
   `PiTower.BeukersZetaTwoIrrationality.beukers_irrational_zeta_two,
   `PiTower.BeukersZetaTwoIrrationality.beukers_zeta_two_irrationality_measure_lt_22,
   `PiTower.BeukersZetaTwoIrrationality.irrational_pi_sq_beukers,
   `PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers,
   `PiTower.BeukersZetaTwoIrrationality.beukers_pi_sq_irrationality_measure_lt_22,
   `PiTower.BeukersZetaThreeIrrationality.beukers_irrational_zeta_three,
   `PiTower.BeukersZetaThreeIrrationality.beukers_zeta_three_irrationality_measure_lt_29,
   `PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality,
   `PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.beukers_pi_irrationality_measure_lt_44,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_434_div_10_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_44_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouville_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.beukers_irrational_log_two,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_53_div_10_log_two,
   `PiTower.RiemannZetaThreeAndDstepMeasure.apery_riemannZeta_three_ne_rat,
   `PiTower.RiemannZetaThreeAndDstepMeasure.apery_irrational_re_riemannZeta_three,
   `PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_re_riemannZeta_three,
   `PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_pi,
   `PiTower.MatsuokaFourierFreeBasel.hasSum_zeta_two_matsuoka,
   `PiTower.MatsuokaFourierFreeBasel.matsuoka_beukers_irrational_pi_sq,
   `PiTower.MatsuokaFourierFreeBasel.matsuoka_not_liouvilleWith_434_div_10_pi,
   `PiTower.MatsuokaFourierFreeBasel.irrational_pi_mul_sqrt_pos_rat,
   `PiTower.SzzbPiMeasurePntFree.szzb_irrational_pi,
   `PiTower.SzzbPiMeasurePntFree.szzb_straight_not_liouvilleWith_22_pi,
   `PiTower.SzzbPiMeasurePntFree.szzb_not_liouvilleWith_11_pi,
   `PiTower.UniformAlladiRobinsonRatLogs.alladi_robinson_irrational_log_succ_div,
   `PiTower.UniformAlladiRobinsonRatLogs.alladi_robinson_not_liouvilleWith_log_succ_div,
   `PiTower.UniformAlladiRobinsonRatLogs.tendsto_arPntFreeExponent_atTop,
   `PiTower.PiTowerTrdegTwo.pi_tower_exists_algebraicIndependent,
   `PiTower.PiTowerTrdegTwo.two_le_trdeg_piTowerSet,
   `PiTower.PiTowerTrdegTwo.two_le_trdeg_field_piTowerSet,
   `PiTower.AsymmetricGelfondAndBarrierLw.gelfond_criterion_asymmetric,
   `PiTower.HansonConstantFreeLcm.lcmUpto_le_three_pow,
   `PiTower.HansonConstantFreeLcm.lcmUpto_mul_50_pow_le_149_pow,
   `PiTower.HansonConstantFreeLcm.cdtRank7Denom_le_pow15,
   `PiTower.HansonConstantFreeLcm.chebAlt30_dvd_lcmUpto,
   `PiTower.BarrierSchanuelDefectAndEulerGs.t4_2_barrier_schanuel_defect_one,
   `PiTower.BarrierSchanuelDefectAndEulerGs.transcendental_exp_pi_mul,
   `PiTower.LaurentAnisotropicCeiling.free_tower_height_matrix_det_ne_zero,
   `PiTower.LaurentAnisotropicCeiling.product_grid_AxK_in_coupled_pi_tower_height_implies_algDep,
   `PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two,
   `PiTower.CoupledPiTowerTrdegTwo.coupled_pi_tower_exists_algebraicIndependent,
   `PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_coupledPiTowerFive,
   `PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_field_coupledPiTowerFive,
   `PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_log2_cbrt_powers,
   `PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_pi_logpi_cbrt_powers,
   `PiTower.CdtKoebeRankTwoPi.two_pow_half_mul_koebeQuadCoeff,
   `PiTower.CdtKoebeRankTwoPi.koebeConformalL_eq_neg_two_log_sin_pi_div_eight,
   `PiTower.CdtKoebeRankTwoPi.koebePenaltyAlpha_eq_neg_two_log_tan_pi_div_sixteen,
   `PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_lt_564_div_25_hanson_298,
   `PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_in_15084_to_15086,
   `PiTower.HeightUniformBarrierAndNivenExp.height_uniform_barrier_schanuel_defect_one,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_exp_int,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_exp_rat,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_log_pos_nat,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_log_rat,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_eq,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzA_div_two_pow_den_dvd_lcmUpto,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zz_prime_window_not_dvd_den_div_two_pow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.exists_zz_cleared_form_multiWindow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_ne_zero_frequently,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zudilin_zz_two_two_three_stage1_master_package,
   `PiTower.OrderedTheoremBLemma51AndClaim1.finrank_vRel_le_one,
   `PiTower.OrderedTheoremBLemma51AndClaim1.finrank_vRel_superroot_le_one,
   `PiTower.OrderedTheoremBLemma51AndClaim1.pairR_kerVec_pos,
   `PiTower.OrderedTheoremBLemma51AndClaim1.affine_fPow_classification,
   `PiTower.OrderedTheoremBLemma51AndClaim1.fQ_no_double_pole_iff,
   `PiTower.SzzbAndHansonPntFreeSharp.szzb_pntFree_not_liouvilleWith_107_div_10_pi,
   `PiTower.SzzbAndHansonPntFreeSharp.lcmUpto_mul_25_pow_le_74_pow,
   `PiTower.SzzbAndHansonPntFreeSharp.szzb_pntFree_not_liouvilleWith_105_div_10_pi,
   `PiTower.GeometricGridGelfondQuartic.pi_tower_exists_algebraicIndependent_five,
   `PiTower.GeometricGridGelfondQuartic.euler_geometric_exists_algebraicIndependent,
   `PiTower.GeometricGridGelfondQuartic.gelfond_quartic_two_pow_exists_algebraicIndependent,
   `PiTower.GeometricGridGelfondQuartic.exp_tower_exists_algebraicIndependent,
   `PiTower.EulerGeometricCubicGrid.log_alg_exists_algIndep_pow,
   `PiTower.EulerGeometricCubicGrid.euler_geometric_exists_algIndep_Icc_two_four,
   `PiTower.EulerGeometricCubicGrid.alternating_real_imag_pi_exists_algIndep,
   `PiTower.EulerGeometricCubicGrid.log_two_exists_algIndep_rpow,
   `PiTower.CdtKoebeRankTwoHankel.splitTaylorMat_det,
   `PiTower.CdtKoebeRankTwoHankel.frequently_splitTaylorMat_koebe_det_ne_zero,
   `PiTower.CdtKoebeRankTwoHankel.complex_log_one_sub_one_sub_I,
   `PiTower.IteratedExpGrowthWallClosure.exists_eval_norm_ge_lagrange,
   `PiTower.IteratedExpGrowthWallClosure.multiTermTet_growth_wall_uniform,
   `PiTower.IteratedExpGrowthWallClosure.towerUPolyEval_schwarz_deficit,
   `PiTower.RamanujanDarbouxUniqueness.ramanujan_darboux_iff,
   `PiTower.RamanujanDarbouxUniqueness.unique_principal_invariant_prime_ideal,
   `PiTower.RamanujanDarbouxUniqueness.o3_cusp_curve_invariant,
   `PiTower.FiveExpReductionAndObstruction.fiveExp_dependent_case,
   `PiTower.FiveExpReductionAndObstruction.finrank_ker_fiveExpCharForm_le_one,
   `PiTower.FiveExpReductionAndObstruction.o3_charKernel_can_be_nonzero,
   `PiTower.FiveExpReductionAndObstruction.o3_fiveExp_torsion_obstruction,
   `PiTower.FiveExpReductionAndObstruction.le_degree_of_iteratedDeriv_charPow_eq_zero,
   `PiTower.CdtKoebeArcsineAndPadeNormality.hankel_koebeQuadCoeff_zero_det,
   `PiTower.CdtKoebeArcsineAndPadeNormality.hankel_koebeQuadLogCoeff_det_pos,
   `PiTower.CdtKoebeArcsineAndPadeNormality.splitTaylorMat_koebe_det_ne_zero,
   `PiTower.CdtKoebeArcsineAndPadeNormality.koebe_pade_vanishing_order_le,
   `PiTower.CdtKoebeArcsineAndPadeNormality.o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_pi,
   `PiTower.ZeroEstimateGaGm3TwoVar.norm_det_add_le,
   `PiTower.ZeroEstimateGaGm3TwoVar.exists_minor_det_ne_zero,
   `PiTower.ZeroEstimateGaGm3TwoVar.iteratedDeriv_eval_curve_gridPoint,
   `PiTower.ZeroEstimateGaGm3TwoVar.linearIndependent_triple_of_isAlgebraic_exp,
   `PiTower.ZeroEstimateGaGm3TwoVar.lattice_rank_two_mod_subtorus,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.rz_pntFree_not_liouvilleWith_52_div_7_log_two,
   `PiTower.OrderedExpBarrierTheoremB.orderedGenericTowerGerm_nonempty,
   `PiTower.OrderedExpBarrierTheoremB.ordered_generic_tower_germ_unconditional,
   `PiTower.OrderedExpBarrierTheoremB.ordered_generic_tower_germ_superroot,
   `PiTower.OrderedExpBarrierTheoremB.ordered_theoremB_base_step_unconditional,
   `PiTower.OrderedExpBarrierTheoremB.o3_ordered_germ_requires_tet4_eq_N,
   `PiTower.RamanujanHomogeneousInvariantPrimes.exists_mem_QR_of_invariant_prime,
   `PiTower.RamanujanHomogeneousInvariantPrimes.delta_mem_of_homogeneous_invariant_prime,
   `PiTower.RamanujanHomogeneousInvariantPrimes.o3_infinite_nonhomogeneous_invariant_primes,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.pureTorus_eq_zero_onScale,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.dW_dvd_iff,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.isRelPrime_dW_of_irreducible,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.exists_torus_poly_mem_of_dW_stable,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.exists_torsion_witness,
   `PiTower.MoonshotFourExpAndTowerReductions.strongFourExpFull_of_ail,
   `PiTower.MoonshotFourExpAndTowerReductions.lock1_strongFourExp_insufficient_for_tet2_pi,
   `PiTower.MoonshotFourExpAndTowerReductions.lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel,
   `PiTower.MoonshotFourExpAndTowerReductions.lock1_strongFourExp_insufficient_for_tet4_22_div_7,
   `PiTower.MoonshotFourExpAndTowerReductions.transcendental_two_rpow_sqrt_two,
   `PiTower.MoonshotFourExpAndTowerReductions.linearIndependent_log_primes,
   `PiTower.MoonshotFourExpAndTowerReductions.linIndep_twoTowerSqrt2Exponents,
   `PiTower.MoonshotFourExpAndTowerReductions.linIndep_ratTowerExponents,
   `PiTower.MoonshotFourExpAndTowerReductions.linIndep_piPowPiExponents,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.eq_exp_of_hom_of_hasDerivAt,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.analytic_pinning,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.satisfiesSchanuelDefect_twistUnit_iff,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.exists_ringEquiv_pi_add_one,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.metric_separation_theorem,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.kronecker_stall,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.kronecker_escape_of_eight_le,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.lock4_kronecker_exponent_balance,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot3_two_bounds,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_two_bounds,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_four_not_int_of_Ioc_1446,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_four_not_int_of_Icc_1447_three_half,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_three_div_two_four_not_int,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.irrational_superRoot3,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.irrational_superRoot3_two,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot3_transcendental_dichotomy,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_transcendental_trichotomy,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.lock1_superRoot3_transcendence_barrier,
   `PiTower.MoonshotGaloisEquivariantBarrier.irreducible_X_pow_sub_C_eisenstein_rat,
   `PiTower.MoonshotGaloisEquivariantBarrier.finrank_adjoin_beta_eq_prime,
   `PiTower.MoonshotGaloisEquivariantBarrier.galois_cyclotomic_linearIndependent,
   `PiTower.MoonshotGaloisEquivariantBarrier.prod_gammaConj_eq_one,
   `PiTower.MoonshotGaloisEquivariantBarrier.lock1b_galois_conjugate_torus_defect_one,
   `PiTower.MoonshotGaloisEquivariantBarrier.lock1b_22_div_7_seven_branch_defect_one,
   `PiTower.MoonshotGaloisEquivariantBarrier.o3_galois_torus_without_top_rung_zero_defect,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.gelfond_schneider_pair_of_isAlgebraic_div,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.transcendental_div_of_exp_pair_algebraic,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.lock4b_gm2_no_algebraic_tangent_derivation,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.lock4b_ga_gm2_no_algebraic_point_and_tangent,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.lock4b_one_pi_tangent_unconditional,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.lock4b_i_pi_log_two_instance,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.kroneckerPolyMat4_det,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.kroneckerExpMat4_tendsto,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.oneVar_twoSqrt2_grid_det_eq_zero,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.kronecker_order_drop_six_to_four_pi_grid,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.farey_open_interval_den_ge,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.superRoot4_two_farey_bounds,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.tetration_four_not_int_on_Ioc_three_half_den_le_19110,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.tetration_five_div_three_four_not_int,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.tetration_seven_div_four_four_not_int,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.tetration_nine_div_five_four_not_int,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.pi_rpow_pi_ne_rat_den_le_556647443347,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.two_tower_sqrt2_ne_rat_den_le_10932,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rat_tetration_four_not_int_of_lt_one,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rational_tower_iff_superRoot4_irrational,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rational_tower_iff_gt_one,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rational_tower_bounded_height,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rat_tetration_four_not_int_of_den_le,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.tetration_201_div_100_four_not_int,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.tetration_41_div_20_four_not_int,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.finrank_adjoin_tetration_two_div_prime,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.minpoly_tetration_two_22_div_7,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.barrier_22_div_7_galois_branches_free,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.rank_eq_of_minor_iff,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.structuralRank_of_ail,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.lock1c_suite_of_ail,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.lock1c_structuralRank_insufficient_all_targets,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.universal_lock4c_of_ail,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.universal_lock4c_injective_kills_mult_complex,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.universal_lock4c_holds_in_lock1_models,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.o3_structuralRank_fails_without_ail,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.log_two_bounds_d62,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.tetration_four_not_int_on_Ioc_three_half_den_le_2406306770199,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.two_tower_sqrt2_ne_rat_den_le_519851026750,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.moonshot_half_trillion_denom_package,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.tetration_twentyone_div_ten_four_not_int,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.tetration_eleven_div_five_four_not_int,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.tetration_nine_div_four_four_not_int,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.anisotropic_one_point_jet_violates_laurent_rank,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_sixteen_div_seven_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_seven_div_three_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_twelve_div_five_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_five_div_two_four_tight_bounds,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_five_div_two_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.frozen_tetration_five_div_two_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_four_not_int_five_halves_ladder,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.o3_tetration_three_four_is_int,
   `PiTower.GaGm3IrreducibleWeightedReduction.iterate_dW_mul,
   `PiTower.GaGm3IrreducibleWeightedReduction.jetOrder_mul_eq_min,
   `PiTower.GaGm3IrreducibleWeightedReduction.exists_irreducible_factor_weighted_jet_gt,
   `PiTower.GaGm3IrreducibleWeightedReduction.two_mul_gridJetSum_torus_lt_onScale,
   `PiTower.GaGm3IrreducibleWeightedReduction.exists_posX0_irreducible_factor_weighted_jet_gt,
   `PiTower.GaGm3IrreducibleWeightedReduction.eq_zero_onScale_of_posX0_irreducible_weighted,
   `PiTower.GaGm3TranslationAndStabilizer.dW_translatePoly_comm,
   `PiTower.GaGm3TranslationAndStabilizer.u_eq_zero_of_mem_principal_stabilizer_posX0,
   `PiTower.GaGm3TranslationAndStabilizer.ideal_stabilizer_x0_dichotomy,
   `PiTower.GaGm3TranslationAndStabilizer.card_principal_posX0_translates_ge_S,
   `PiTower.GaGm3TranslationAndStabilizer.isRelPrime_translates_of_irreducible,
   `PiTower.GaGm3TranslationAndStabilizer.torus12_injective_on_int_grid,
   `PiTower.GaGm3TranslationAndStabilizer.support_diff_proportional_of_torus_stabilizer,
   `PiTower.GaGm3BigradedHilbertAndDescent.finrank_degBox,
   `PiTower.GaGm3BigradedHilbertAndDescent.finrank_mulBox_sup_add,
   `PiTower.GaGm3BigradedHilbertAndDescent.sum_add_finrank_le_of_jetVanish,
   `PiTower.GaGm3BigradedHilbertAndDescent.sum_le_bidegree_of_isRelPrime,
   `PiTower.GaGm3BigradedHilbertAndDescent.x0x3_zero_estimate_of_bounds,
   `PiTower.GaGm3BigradedHilbertAndDescent.x0x3_eq_zero_onScale,
   `PiTower.GaGm3BigradedHilbertAndDescent.gaGm3ZeroEstimateOnScale_x0x3_slice,
   `PiTower.GaGm3BigradedHilbertAndDescent.codim_two_descent_of_irreducible,
   `PiTower.GaGm3BigradedHilbertAndDescent.finrank_solution_space_add_le_onScale,
   `PiTower.GaGm3BigradedHilbertAndDescent.x0x3_weighted_grid_bound_onScale,
   `PiTower.GaGm3BigradedHilbertAndDescent.exists_large_solution_space_zero_zero,
   `PiTower.GaGm3BigradedHilbertAndDescent.exists_large_solution_space_tau_zero,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.exists_translate_eigenvector_of_stable,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.exists_x0Free_eigenvector_of_u_ne_zero,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.prime_contains_x0Free_prime,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.lattice_stabilizer_dichotomy,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.elimX0_dW_of_isRelPrime,
   `PiTower.GaGm3RankOneStabilizerClosure.x0x3_weighted_gridJetSum_le_onScale,
   `PiTower.GaGm3RankOneStabilizerClosure.dW_liftRankOne,
   `PiTower.GaGm3RankOneStabilizerClosure.jetOrder_liftRankOne,
   `PiTower.GaGm3RankOneStabilizerClosure.irreducible_of_irreducible_liftRankOne,
   `PiTower.GaGm3RankOneStabilizerClosure.nontrivial_stabilizer_weighted_gridJetSum_le_onScale,
   `PiTower.GaGm3RankOneStabilizerClosure.eq_zero_onScale_of_zero_stabilizer_irreducible]

private def c3StagedRoots : List Name :=
  [`PiTower.ZudilinNonInjectiveAndLogThree.hankel_not_rat_log_three]

private def logBannedHermiteConstPrefixes : List Name :=
  [`HermiteLindemann,
   `PiTower.HermiteLindemann,
   `PiTower.transcendental_log_of_isAlgebraic_pos_ne_one,
   `PiTower.transcendental_log_nat,
   `PiTower.transcendental_log_int,
   `PiTower.transcendental_exp_of_isAlgebraic_ne_zero,
   `PiTower.transcendental_real_exp_of_isAlgebraic_ne_zero,
   `LindemannWeierstrass]

private def logBannedHermiteModPrefixes : List Name :=
  [`PiTower.Verified.HermiteLindemann,
   `PiTower.Verified.LogTranscendence,
   `PiTower.Verified.PiTranscendental,
   `Mathlib.NumberTheory.Transcendental.Lindemann]

/-- Additional ban on `HermiteLindemann` / `PiTower.HermiteLindemann` / `Lindemann` for elementary
    Beukers/Hankel logarithm irrationality theorems (`beukers_irrational_log_two` and
    staged `hankel_not_rat_log_three`). -/
private def isBannedHermiteLindemannLog (env : Environment) (declName : Name) : Bool :=
  hasConstPrefixOrEq logBannedHermiteConstPrefixes declName ||
    isDefinedInModPrefix env logBannedHermiteModPrefixes declName

private def logMandatoryRoots : List Name :=
  [`PiTower.EffectivePiAndLogTwoMeasures.beukers_irrational_log_two,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_53_div_10_log_two,
   `PiTower.UniformAlladiRobinsonRatLogs.alladi_robinson_irrational_log_succ_div,
   `PiTower.UniformAlladiRobinsonRatLogs.alladi_robinson_not_liouvilleWith_log_succ_div,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_exp_int,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_exp_rat,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_log_pos_nat,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_log_rat,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_eq,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzA_div_two_pow_den_dvd_lcmUpto,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zz_prime_window_not_dvd_den_div_two_pow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.exists_zz_cleared_form_multiWindow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_ne_zero_frequently,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zudilin_zz_two_two_three_stage1_master_package,
   `PiTower.RukhadzeHataLogTwoMeasure.not_liouvilleWith_41_div_10_log_two,
   `PiTower.RukhadzeHataLogTwoMeasure.not_liouvilleWith_81_div_20_log_two,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.rz_pntFree_not_liouvilleWith_52_div_7_log_two,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.not_liouvilleWith_39_div_10_log_two,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.not_liouvilleWith_74_div_19_log_two]

private def logStagedRoots : List Name :=
  [`PiTower.ZudilinNonInjectiveAndLogThree.hankel_not_rat_log_three]

private def c4BannedConstPrefixes : List Name :=
  [`PiTower.SchanuelConjecture,
   `PiTower.SchanuelImpliesTet4.SchanuelProp,
   `PiTower.SchanuelImpliesTet4.SchanuelConjecture,
   `PiTower.SchanuelAt,
   `PiTower.MinimalHypotheses.SchanuelAt,
   `PiTower.FrozenRound3.SchanuelAt,
   `PiTower.SchanuelAtPiTower,
   `PiTower.ConditionalReductions.SchanuelAtPiTower,
   `PiTower.TowerSchanuelUpTo4,
   `PiTower.ConditionalReductions.TowerSchanuelUpTo4,
   `PiTower.CoupledComplexTowerRank4.Schanuel4Prop,
   `PiTower.RealSuperRootBarrier.RealSchanuel,
   `PiTower.MoonshotFourExpAndTowerReductions.StrongFourExponentialsFullProp,
   `PiTower.MoonshotFourExpAndTowerReductions.StrongFourExponentialsProp,
   `PiTower.MoonshotFourExpAndTowerReductions.RealSchanuelAt,
   `PiTower.MoonshotFourExpAndTowerReductions.RealSchanuelProp,
   `PiTower.MoonshotFourExpAndTowerReductions.ComplexSchanuelProp,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.SchanuelOnAlgebraicLine,
   `PiTower.FiveExponentialsTheorem.FiveExponentialsStatement,
   `PiTower.FrozenRound5.T_R5_five_exponentials,
   `PiTower.FiveExpReductionAndObstruction.NormalizedFiveExpProp,
   `PiTower.ZeroEstimateGaGm3TwoVar.GaGm3ZeroEstimateAt,
   `PiTower.ZeroEstimateGaGm3TwoVar.GaGm3ZeroEstimate,
   `PiTower.ZeroEstimateGaGm3TwoVar.GaGm3ZeroEstimateOnScale,
   `PiTower.ZeroEstimateGaGm3TwoVar.GaGm3ZeroEstimateStatement,
   `PiTower.ZeroEstimateGaGm3TwoVar.GaGm3ZeroEstimateOnScaleStatement,
   `PiTower.GaGm3BigradedHilbertAndDescent.GaGm3JetRankAt,
   `PiTower.GaGm3BigradedHilbertAndDescent.GaGm3JetRankOnScale,
   `PiTower.GaGm3BigradedHilbertAndDescent.GaGm3JetRankOnScaleStatement,
   `PiTower.FourExponentialsConjecture,
   `PiTower.ObstructionTheory.FourExponentialsConjecture,
   `PiTower.NesterenkoTheoremProp,
   `PiTower.NesterenkoModular.NesterenkoTheoremProp,
   `PiTower.NesterenkoModularTowerLift,
   `PiTower.NesterenkoModular.NesterenkoModularTowerLift,
   `PiTower.HolonomyCauchyAndVandermonde.CauchySphereRelationWeakOverconvergence,
   `PiTower.HolonomyCauchyAndVandermonde.CauchySphereRelationWithoutOverconvergence,
   `PiTower.HadamardDeterminantBound.HadamardEvalDetWeakThreshold]

/-- Rule C4 (`UnconditionalTypeFreeOfConjectures`): bans named open conjecture `Prop` constants
    from the `.type` transitive closure of all unconditional mandatory and staged roots. -/
private def isBannedC4 (_env : Environment) (declName : Name) : Bool :=
  hasConstPrefixOrEq c4BannedConstPrefixes declName

private def c4MandatoryRoots : List Name :=
  [`PiTower.ChebyshevSubThreeLcm.lcmUpto_mul_50_pow_le,
   `PiTower.ChebyshevSubThreeLcm.chebyshev_sub_three_master_package,
   `PiTower.BeukersZetaTwoIrrationality.beukers_irrational_zeta_two,
   `PiTower.BeukersZetaTwoIrrationality.beukers_zeta_two_irrationality_measure_lt_22,
   `PiTower.BeukersZetaTwoIrrationality.irrational_pi_sq_beukers,
   `PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers,
   `PiTower.BeukersZetaTwoIrrationality.beukers_pi_sq_irrationality_measure_lt_22,
   `PiTower.BeukersZetaThreeIrrationality.beukers_irrational_zeta_three,
   `PiTower.BeukersZetaThreeIrrationality.beukers_zeta_three_irrationality_measure_lt_29,
   `PiTower.PiHankelHolonomyIrrationality.piMomentIntegrality,
   `PiTower.PiHankelHolonomyIrrationality.holonomy_hankel_not_rat_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.beukers_pi_irrationality_measure_lt_44,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_434_div_10_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_44_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouville_pi,
   `PiTower.EffectivePiAndLogTwoMeasures.beukers_irrational_log_two,
   `PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_53_div_10_log_two,
   `PiTower.RiemannZetaThreeAndDstepMeasure.apery_riemannZeta_three_ne_rat,
   `PiTower.RiemannZetaThreeAndDstepMeasure.apery_irrational_re_riemannZeta_three,
   `PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_re_riemannZeta_three,
   `PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_pi,
   `PiTower.MatsuokaFourierFreeBasel.hasSum_zeta_two_matsuoka,
   `PiTower.MatsuokaFourierFreeBasel.matsuoka_beukers_irrational_pi_sq,
   `PiTower.MatsuokaFourierFreeBasel.matsuoka_not_liouvilleWith_434_div_10_pi,
   `PiTower.MatsuokaFourierFreeBasel.irrational_pi_mul_sqrt_pos_rat,
   `PiTower.SzzbPiMeasurePntFree.szzb_irrational_pi,
   `PiTower.SzzbPiMeasurePntFree.szzb_straight_not_liouvilleWith_22_pi,
   `PiTower.SzzbPiMeasurePntFree.szzb_not_liouvilleWith_11_pi,
   `PiTower.WeakPntSzzbAndPrimeWindow.szzb_weakPnt_not_liouvilleWith_86_div_10_pi,
   `PiTower.UniformAlladiRobinsonRatLogs.alladi_robinson_irrational_log_succ_div,
   `PiTower.UniformAlladiRobinsonRatLogs.alladi_robinson_not_liouvilleWith_log_succ_div,
   `PiTower.UniformAlladiRobinsonRatLogs.tendsto_arPntFreeExponent_atTop,
   `PiTower.PiTowerTrdegTwo.pi_tower_exists_algebraicIndependent,
   `PiTower.PiTowerTrdegTwo.two_le_trdeg_piTowerSet,
   `PiTower.PiTowerTrdegTwo.two_le_trdeg_field_piTowerSet,
   `PiTower.BarrierModelsSatisfyAil.t4_2_barrier_full_transcendence_suite,
   `PiTower.AsymmetricGelfondAndBarrierLw.gelfond_criterion_asymmetric,
   `PiTower.HansonConstantFreeLcm.lcmUpto_le_three_pow,
   `PiTower.HansonConstantFreeLcm.lcmUpto_mul_50_pow_le_149_pow,
   `PiTower.HansonConstantFreeLcm.cdtRank7Denom_le_pow15,
   `PiTower.HansonConstantFreeLcm.chebAlt30_dvd_lcmUpto,
   `PiTower.BarrierSchanuelDefectAndEulerGs.t4_2_barrier_schanuel_defect_one,
   `PiTower.BarrierSchanuelDefectAndEulerGs.transcendental_exp_pi_mul,
   `PiTower.LaurentAnisotropicCeiling.free_tower_height_matrix_det_ne_zero,
   `PiTower.LaurentAnisotropicCeiling.product_grid_AxK_in_coupled_pi_tower_height_implies_algDep,
   `PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two,
   `PiTower.CoupledPiTowerTrdegTwo.coupled_pi_tower_exists_algebraicIndependent,
   `PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_coupledPiTowerFive,
   `PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_field_coupledPiTowerFive,
   `PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_log2_cbrt_powers,
   `PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_pi_logpi_cbrt_powers,
   `PiTower.CdtKoebeRankTwoPi.two_pow_half_mul_koebeQuadCoeff,
   `PiTower.CdtKoebeRankTwoPi.koebeConformalL_eq_neg_two_log_sin_pi_div_eight,
   `PiTower.CdtKoebeRankTwoPi.koebePenaltyAlpha_eq_neg_two_log_tan_pi_div_sixteen,
   `PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_lt_564_div_25_hanson_298,
   `PiTower.CdtKoebeRankTwoPi.cdt_koebe_muHol_in_15084_to_15086,
   `PiTower.HeightUniformBarrierAndNivenExp.height_uniform_barrier_schanuel_defect_one,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_exp_int,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_exp_rat,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_log_pos_nat,
   `PiTower.HeightUniformBarrierAndNivenExp.niven_irrational_log_rat,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_eq,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzA_div_two_pow_den_dvd_lcmUpto,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zz_prime_window_not_dvd_den_div_two_pow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.exists_zz_cleared_form_multiWindow,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zzI_ne_zero_frequently,
   `PiTower.ZudilinZzTwoTwoThreeIntegrality.zudilin_zz_two_two_three_stage1_master_package,
   `PiTower.OrderedTheoremBLemma51AndClaim1.finrank_vRel_le_one,
   `PiTower.OrderedTheoremBLemma51AndClaim1.finrank_vRel_superroot_le_one,
   `PiTower.OrderedTheoremBLemma51AndClaim1.pairR_kerVec_pos,
   `PiTower.OrderedTheoremBLemma51AndClaim1.affine_fPow_classification,
   `PiTower.OrderedTheoremBLemma51AndClaim1.fQ_no_double_pole_iff,
   `PiTower.SzzbAndHansonPntFreeSharp.szzb_pntFree_not_liouvilleWith_107_div_10_pi,
   `PiTower.SzzbAndHansonPntFreeSharp.lcmUpto_mul_25_pow_le_74_pow,
   `PiTower.SzzbAndHansonPntFreeSharp.szzb_pntFree_not_liouvilleWith_105_div_10_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.abs_zzFourB_le_21852_pow,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.abs_zzI_le_parabola,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_8_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_15_div_2_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_711_div_100_pi,
   `PiTower.ZudilinZzTwoTwoThreeMeasure.zz_not_liouvilleWith_1421_div_200_pi,
   `PiTower.GeometricGridGelfondQuartic.pi_tower_exists_algebraicIndependent_five,
   `PiTower.GeometricGridGelfondQuartic.euler_geometric_exists_algebraicIndependent,
   `PiTower.GeometricGridGelfondQuartic.gelfond_quartic_two_pow_exists_algebraicIndependent,
   `PiTower.GeometricGridGelfondQuartic.exp_tower_exists_algebraicIndependent,
   `PiTower.EulerGeometricCubicGrid.log_alg_exists_algIndep_pow,
   `PiTower.EulerGeometricCubicGrid.euler_geometric_exists_algIndep_Icc_two_four,
   `PiTower.EulerGeometricCubicGrid.alternating_real_imag_pi_exists_algIndep,
   `PiTower.EulerGeometricCubicGrid.log_two_exists_algIndep_rpow,
   `PiTower.CdtKoebeRankTwoHankel.splitTaylorMat_det,
   `PiTower.CdtKoebeRankTwoHankel.frequently_splitTaylorMat_koebe_det_ne_zero,
   `PiTower.CdtKoebeRankTwoHankel.complex_log_one_sub_one_sub_I,
   `PiTower.IteratedExpGrowthWallClosure.exists_eval_norm_ge_lagrange,
   `PiTower.IteratedExpGrowthWallClosure.multiTermTet_growth_wall_uniform,
   `PiTower.IteratedExpGrowthWallClosure.towerUPolyEval_schwarz_deficit,
   `PiTower.RukhadzeHataLogTwoMeasure.not_liouvilleWith_41_div_10_log_two,
   `PiTower.RukhadzeHataLogTwoMeasure.not_liouvilleWith_81_div_20_log_two,
   `PiTower.RamanujanDarbouxUniqueness.ramanujan_darboux_iff,
   `PiTower.RamanujanDarbouxUniqueness.unique_principal_invariant_prime_ideal,
   `PiTower.RamanujanDarbouxUniqueness.o3_cusp_curve_invariant,
   `PiTower.FiveExpReductionAndObstruction.fiveExp_dependent_case,
   `PiTower.FiveExpReductionAndObstruction.finrank_ker_fiveExpCharForm_le_one,
   `PiTower.FiveExpReductionAndObstruction.o3_charKernel_can_be_nonzero,
   `PiTower.FiveExpReductionAndObstruction.o3_fiveExp_torsion_obstruction,
   `PiTower.FiveExpReductionAndObstruction.le_degree_of_iteratedDeriv_charPow_eq_zero,
   `PiTower.CdtKoebeArcsineAndPadeNormality.hankel_koebeQuadCoeff_zero_det,
   `PiTower.CdtKoebeArcsineAndPadeNormality.hankel_koebeQuadLogCoeff_det_pos,
   `PiTower.CdtKoebeArcsineAndPadeNormality.splitTaylorMat_koebe_det_ne_zero,
   `PiTower.CdtKoebeArcsineAndPadeNormality.koebe_pade_vanishing_order_le,
   `PiTower.CdtKoebeArcsineAndPadeNormality.o3_hankel_koebeQuadCoeff_shift_one_eq_zero_iff,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq,
   `PiTower.HataZetaTwoPrimeWindowMeasure.beukers_pntFree_not_liouvilleWith_41_pi,
   `PiTower.HataZetaTwoPrimeWindowMeasure.rv_not_liouvilleWith_28_div_5_zetaTwo,
   `PiTower.HataZetaTwoPrimeWindowMeasure.rv_not_liouvilleWith_28_div_5_pi_sq,
   `PiTower.HataZetaTwoPrimeWindowMeasure.rv_not_liouvilleWith_56_div_5_pi,
   `PiTower.ZeroEstimateGaGm3TwoVar.norm_det_add_le,
   `PiTower.ZeroEstimateGaGm3TwoVar.exists_minor_det_ne_zero,
   `PiTower.ZeroEstimateGaGm3TwoVar.iteratedDeriv_eval_curve_gridPoint,
   `PiTower.ZeroEstimateGaGm3TwoVar.linearIndependent_triple_of_isAlgebraic_exp,
   `PiTower.ZeroEstimateGaGm3TwoVar.lattice_rank_two_mod_subtorus,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.rz_pntFree_not_liouvilleWith_52_div_7_log_two,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.not_liouvilleWith_39_div_10_log_two,
   `PiTower.RukhadzeZudilinLogTwoSharpMeasure.not_liouvilleWith_74_div_19_log_two,
   `PiTower.OrderedExpBarrierTheoremB.orderedGenericTowerGerm_nonempty,
   `PiTower.OrderedExpBarrierTheoremB.ordered_generic_tower_germ_unconditional,
   `PiTower.OrderedExpBarrierTheoremB.ordered_generic_tower_germ_superroot,
   `PiTower.OrderedExpBarrierTheoremB.ordered_theoremB_base_step_unconditional,
   `PiTower.OrderedExpBarrierTheoremB.o3_ordered_germ_requires_tet4_eq_N,
   `PiTower.RamanujanHomogeneousInvariantPrimes.exists_mem_QR_of_invariant_prime,
   `PiTower.RamanujanHomogeneousInvariantPrimes.delta_mem_of_homogeneous_invariant_prime,
   `PiTower.RamanujanHomogeneousInvariantPrimes.o3_infinite_nonhomogeneous_invariant_primes,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.pureTorus_eq_zero_onScale,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.dW_dvd_iff,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.isRelPrime_dW_of_irreducible,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.exists_torus_poly_mem_of_dW_stable,
   `PiTower.GaGm3TorusAndSubgroupZeroEstimate.exists_torsion_witness,
   `PiTower.MoonshotFourExpAndTowerReductions.strongFourExpFull_of_ail,
   `PiTower.MoonshotFourExpAndTowerReductions.lock1_strongFourExp_insufficient_for_tet2_pi,
   `PiTower.MoonshotFourExpAndTowerReductions.lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel,
   `PiTower.MoonshotFourExpAndTowerReductions.lock1_strongFourExp_insufficient_for_tet4_22_div_7,
   `PiTower.MoonshotFourExpAndTowerReductions.transcendental_two_rpow_sqrt_two,
   `PiTower.MoonshotFourExpAndTowerReductions.linearIndependent_log_primes,
   `PiTower.MoonshotFourExpAndTowerReductions.linIndep_twoTowerSqrt2Exponents,
   `PiTower.MoonshotFourExpAndTowerReductions.linIndep_ratTowerExponents,
   `PiTower.MoonshotFourExpAndTowerReductions.linIndep_piPowPiExponents,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.eq_exp_of_hom_of_hasDerivAt,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.analytic_pinning,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.satisfiesSchanuelDefect_twistUnit_iff,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.exists_ringEquiv_pi_add_one,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.metric_separation_theorem,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.kronecker_stall,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.kronecker_escape_of_eight_le,
   `PiTower.MoonshotZeroDefectAnalyticRigidity.lock4_kronecker_exponent_balance,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot3_two_bounds,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_two_bounds,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_four_not_int_of_Ioc_1446,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_four_not_int_of_Icc_1447_three_half,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.tetration_three_div_two_four_not_int,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.irrational_superRoot3,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.irrational_superRoot3_two,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot3_transcendental_dichotomy,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_transcendental_trichotomy,
   `PiTower.MoonshotSuperRootDichotomyAndBounds.lock1_superRoot3_transcendence_barrier,
   `PiTower.MoonshotGaloisEquivariantBarrier.irreducible_X_pow_sub_C_eisenstein_rat,
   `PiTower.MoonshotGaloisEquivariantBarrier.finrank_adjoin_beta_eq_prime,
   `PiTower.MoonshotGaloisEquivariantBarrier.galois_cyclotomic_linearIndependent,
   `PiTower.MoonshotGaloisEquivariantBarrier.prod_gammaConj_eq_one,
   `PiTower.MoonshotGaloisEquivariantBarrier.lock1b_galois_conjugate_torus_defect_one,
   `PiTower.MoonshotGaloisEquivariantBarrier.lock1b_22_div_7_seven_branch_defect_one,
   `PiTower.MoonshotGaloisEquivariantBarrier.o3_galois_torus_without_top_rung_zero_defect,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.gelfond_schneider_pair_of_isAlgebraic_div,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.transcendental_div_of_exp_pair_algebraic,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.lock4b_gm2_no_algebraic_tangent_derivation,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.lock4b_ga_gm2_no_algebraic_point_and_tangent,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.lock4b_one_pi_tangent_unconditional,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.lock4b_i_pi_log_two_instance,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.kroneckerPolyMat4_det,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.kroneckerExpMat4_tendsto,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.oneVar_twoSqrt2_grid_det_eq_zero,
   `PiTower.MoonshotDerivativeObstructionAndKroneckerDrop.kronecker_order_drop_six_to_four_pi_grid,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.farey_open_interval_den_ge,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.superRoot4_two_farey_bounds,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.tetration_four_not_int_on_Ioc_three_half_den_le_19110,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.tetration_five_div_three_four_not_int,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.tetration_seven_div_four_four_not_int,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.tetration_nine_div_five_four_not_int,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.pi_rpow_pi_ne_rat_den_le_556647443347,
   `PiTower.MoonshotFareySuperRootAndRationalExclusion.two_tower_sqrt2_ne_rat_den_le_10932,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rat_tetration_four_not_int_of_lt_one,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rational_tower_iff_superRoot4_irrational,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rational_tower_iff_gt_one,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rational_tower_bounded_height,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.rat_tetration_four_not_int_of_den_le,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.tetration_201_div_100_four_not_int,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.tetration_41_div_20_four_not_int,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.finrank_adjoin_tetration_two_div_prime,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.minpoly_tetration_two_22_div_7,
   `PiTower.MoonshotRationalTowerGaloisAndBounds.barrier_22_div_7_galois_branches_free,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.rank_eq_of_minor_iff,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.structuralRank_of_ail,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.lock1c_suite_of_ail,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.lock1c_structuralRank_insufficient_all_targets,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.universal_lock4c_of_ail,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.universal_lock4c_injective_kills_mult_complex,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.universal_lock4c_holds_in_lock1_models,
   `PiTower.MoonshotStructuralRankAndUniversalLock4c.o3_structuralRank_fails_without_ail,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.log_two_bounds_d62,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.tetration_four_not_int_on_Ioc_three_half_den_le_2406306770199,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.two_tower_sqrt2_ne_rat_den_le_519851026750,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.moonshot_half_trillion_denom_package,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.tetration_twentyone_div_ten_four_not_int,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.tetration_eleven_div_five_four_not_int,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.tetration_nine_div_four_four_not_int,
   `PiTower.MoonshotTrillionDenomAndSuperExpRationals.anisotropic_one_point_jet_violates_laurent_rank,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_sixteen_div_seven_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_seven_div_three_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_twelve_div_five_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_five_div_two_four_tight_bounds,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_five_div_two_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.frozen_tetration_five_div_two_four_not_int,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.tetration_four_not_int_five_halves_ladder,
   `PiTower.MoonshotFiveHalvesTowerNonIntegrality.o3_tetration_three_four_is_int,
   `PiTower.GaGm3IrreducibleWeightedReduction.iterate_dW_mul,
   `PiTower.GaGm3IrreducibleWeightedReduction.jetOrder_mul_eq_min,
   `PiTower.GaGm3IrreducibleWeightedReduction.exists_irreducible_factor_weighted_jet_gt,
   `PiTower.GaGm3IrreducibleWeightedReduction.two_mul_gridJetSum_torus_lt_onScale,
   `PiTower.GaGm3IrreducibleWeightedReduction.exists_posX0_irreducible_factor_weighted_jet_gt,
   `PiTower.GaGm3IrreducibleWeightedReduction.eq_zero_onScale_of_posX0_irreducible_weighted,
   `PiTower.GaGm3TranslationAndStabilizer.dW_translatePoly_comm,
   `PiTower.GaGm3TranslationAndStabilizer.u_eq_zero_of_mem_principal_stabilizer_posX0,
   `PiTower.GaGm3TranslationAndStabilizer.ideal_stabilizer_x0_dichotomy,
   `PiTower.GaGm3TranslationAndStabilizer.card_principal_posX0_translates_ge_S,
   `PiTower.GaGm3TranslationAndStabilizer.isRelPrime_translates_of_irreducible,
   `PiTower.GaGm3TranslationAndStabilizer.torus12_injective_on_int_grid,
   `PiTower.GaGm3TranslationAndStabilizer.support_diff_proportional_of_torus_stabilizer,
   `PiTower.GaGm3BigradedHilbertAndDescent.finrank_degBox,
   `PiTower.GaGm3BigradedHilbertAndDescent.finrank_mulBox_sup_add,
   `PiTower.GaGm3BigradedHilbertAndDescent.sum_add_finrank_le_of_jetVanish,
   `PiTower.GaGm3BigradedHilbertAndDescent.sum_le_bidegree_of_isRelPrime,
   `PiTower.GaGm3BigradedHilbertAndDescent.x0x3_zero_estimate_of_bounds,
   `PiTower.GaGm3BigradedHilbertAndDescent.x0x3_eq_zero_onScale,
   `PiTower.GaGm3BigradedHilbertAndDescent.gaGm3ZeroEstimateOnScale_x0x3_slice,
   `PiTower.GaGm3BigradedHilbertAndDescent.codim_two_descent_of_irreducible,
   `PiTower.GaGm3BigradedHilbertAndDescent.finrank_solution_space_add_le_onScale,
   `PiTower.GaGm3BigradedHilbertAndDescent.x0x3_weighted_grid_bound_onScale,
   `PiTower.GaGm3BigradedHilbertAndDescent.exists_large_solution_space_zero_zero,
   `PiTower.GaGm3BigradedHilbertAndDescent.exists_large_solution_space_tau_zero,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.exists_translate_eigenvector_of_stable,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.exists_x0Free_eigenvector_of_u_ne_zero,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.prime_contains_x0Free_prime,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.lattice_stabilizer_dichotomy,
   `PiTower.GaGm3MultiHomogeneousChowAndElimination.elimX0_dW_of_isRelPrime,
   `PiTower.GaGm3RankOneStabilizerClosure.x0x3_weighted_gridJetSum_le_onScale,
   `PiTower.GaGm3RankOneStabilizerClosure.dW_liftRankOne,
   `PiTower.GaGm3RankOneStabilizerClosure.jetOrder_liftRankOne,
   `PiTower.GaGm3RankOneStabilizerClosure.irreducible_of_irreducible_liftRankOne,
   `PiTower.GaGm3RankOneStabilizerClosure.nontrivial_stabilizer_weighted_gridJetSum_le_onScale,
   `PiTower.GaGm3RankOneStabilizerClosure.eq_zero_onScale_of_zero_stabilizer_irreducible]

private def c4StagedRoots : List Name :=
  [`PiTower.WeakPntClassicalMeasures.not_liouvilleWith_24_pi,
   `PiTower.ZudilinNonInjectiveAndLogThree.hankel_not_rat_log_three]

private def failAudit (msg : String) : IO α :=
  throw (IO.userError s!"[GATE 5 FAIL] {msg}")

/-- Verify statement/type-only clean-room ban rule `ruleName` (Rule `C4`) across `mandatoryRoots`
    and `stagedRoots` using `collectTypeTransitiveConstsAux`. -/
private def verifyTypeCleanRoomRule (env : Environment) (ruleName : String)
    (isBanned : Environment → Name → Bool)
    (mandatoryRoots : List Name) (stagedRoots : List Name) : IO Unit := do
  let mut typeClean : Std.HashSet Name := {}
  for root in mandatoryRoots do
    if (env.find? root).isNone then
      failAudit s!"{ruleName}: mandatory root declaration `{root}` not found in PiTower environment"
    let deltaClosure := collectTypeTransitiveConstsAux env root typeClean
    for c in deltaClosure do
      if isBanned env c then
        let defMod := (getDefiningModule? env c).getD .anonymous
        failAudit s!"{ruleName} VIOLATION: mandatory root `{root}` statement type transitively depends on banned conjecture `{c}` (defined in `{defMod}`)"
    for c in deltaClosure do
      typeClean := typeClean.insert c
  for root in stagedRoots do
    if env.contains root then
      let deltaClosure := collectTypeTransitiveConstsAux env root typeClean
      for c in deltaClosure do
        if isBanned env c then
          let defMod := (getDefiningModule? env c).getD .anonymous
          failAudit s!"{ruleName} VIOLATION: staged root `{root}` statement type transitively depends on banned conjecture `{c}` (defined in `{defMod}`)"
      for c in deltaClosure do
        typeClean := typeClean.insert c

/-- True when `declName` is clean under all clean-room rules (`C1`, `C2`, `C3`, `C3b`, and `Lindemann`).
    Any constant whose transitive closure is `isUniversallyCleanConst` can never reach a banned
    constant under any rule, allowing a single shared `universallyClean` memo table across all
    rules and positive controls (~1.2s total across 55,000+ transitive constants). -/
private def isUniversallyCleanConst (env : Environment) (declName : Name) : Bool :=
  !isBannedC1 env declName &&
    !isBannedC2 env declName &&
    !isBannedC3 env declName &&
    !isBannedHermiteLindemannLog env declName &&
    !isBannedLindemannMod env declName

/-- Verify a clean-room ban rule `ruleName` across `mandatoryRoots` (which MUST exist in `env`)
    and `stagedRoots` (which are audited automatically whenever `env.contains root`), updating and
    reusing the shared `universallyClean` set alongside rule-specific `verifiedClean`. -/
private def verifyCleanRoomRule (env : Environment) (ruleName : String)
    (isBanned : Environment → Name → Bool)
    (mandatoryRoots : List Name) (stagedRoots : List Name)
    (universallyClean : Std.HashSet Name) : IO (Std.HashSet Name) := do
  let mut uClean := universallyClean
  let mut ruleClean : Std.HashSet Name := uClean
  let mut ruleEqualsUniv : Bool := true
  for root in mandatoryRoots do
    if (env.find? root).isNone then
      failAudit s!"{ruleName}: mandatory root declaration `{root}` not found in PiTower environment"
    let deltaClosure := collectTransitiveConstsAux env root ruleClean
    let mut allUnivClean := ruleEqualsUniv
    for c in deltaClosure do
      if isBanned env c then
        let defMod := (getDefiningModule? env c).getD .anonymous
        failAudit s!"{ruleName} VIOLATION: mandatory root `{root}` transitively depends on banned constant `{c}` (defined in `{defMod}`)"
      if allUnivClean && !isUniversallyCleanConst env c then
        allUnivClean := false
    if !allUnivClean then
      ruleEqualsUniv := false
    for c in deltaClosure do
      ruleClean := ruleClean.insert c
      if allUnivClean then
        uClean := uClean.insert c
  for root in stagedRoots do
    if env.contains root then
      let deltaClosure := collectTransitiveConstsAux env root ruleClean
      let mut allUnivClean := ruleEqualsUniv
      for c in deltaClosure do
        if isBanned env c then
          let defMod := (getDefiningModule? env c).getD .anonymous
          failAudit s!"{ruleName} VIOLATION: staged root `{root}` transitively depends on banned constant `{c}` (defined in `{defMod}`)"
        if allUnivClean && !isUniversallyCleanConst env c then
          allUnivClean := false
      if !allUnivClean then
        ruleEqualsUniv := false
      for c in deltaClosure do
        ruleClean := ruleClean.insert c
        if allUnivClean then
          uClean := uClean.insert c
  return uClean

/-- Built-in positive-control self-checks ensuring our C1 (`Lindemann`) and C2 (`hasSum_zeta_two`)
    transitive-closure detectors are live and never go blind. -/
private def runClosurePositiveControls (env : Environment)
    (universallyClean : Std.HashSet Name := {}) : IO Unit := do
  -- Positive Control 1: `PiTower.transcendental_pi` (or `PiTower.PiTranscendental.transcendental_pi`)
  -- MUST trigger the `Lindemann` detector (`Mathlib.NumberTheory.Transcendental.Lindemann.*`).
  let transPiRoot ←
    if env.contains `PiTower.transcendental_pi then
      pure `PiTower.transcendental_pi
    else if env.contains `PiTower.PiTranscendental.transcendental_pi then
      pure `PiTower.PiTranscendental.transcendental_pi
    else
      failAudit "Positive-control root `PiTower.transcendental_pi` missing from environment"
  let transPiClosure := collectTransitiveConstsAux env transPiRoot universallyClean
  let mut caughtLindemann := false
  for c in transPiClosure do
    if isBannedLindemannMod env c && isBannedC1 env c then
      caughtLindemann := true
  if !caughtLindemann then
    failAudit s!"Positive-control self-check FAILED: `{transPiRoot}` did NOT trigger the C1 `Lindemann` detector (`Mathlib.NumberTheory.Transcendental.Lindemann.*`)"

  -- Positive Control 2: `PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers`
  -- MUST trigger the `hasSum_zeta_two` detector (`Rule C2`).
  let beukersPiRoot := `PiTower.BeukersZetaTwoIrrationality.irrational_pi_beukers
  if (env.find? beukersPiRoot).isNone then
    failAudit s!"Positive-control root `{beukersPiRoot}` missing from environment"
  let beukersPiClosure := collectTransitiveConstsAux env beukersPiRoot universallyClean
  let mut caughtZetaTwo := false
  for c in beukersPiClosure do
    if isBannedC2 env c then
      caughtZetaTwo := true
  if !caughtZetaTwo then
    failAudit s!"Positive-control self-check FAILED: `{beukersPiRoot}` did NOT trigger the C2 `hasSum_zeta_two` detector"

  -- Positive Control 3: `PiTower.WeakPntClassicalMeasures.not_liouvilleWith_24_pi` (when present)
  -- MUST trigger the `WeakPNT` / `WienerIkehara` detector (`Rule C3`).
  let weakPntRoot := `PiTower.WeakPntClassicalMeasures.not_liouvilleWith_24_pi
  if env.contains weakPntRoot then
    let weakPntClosure := collectTransitiveConstsAux env weakPntRoot universallyClean
    let mut caughtWeakPnt := false
    for c in weakPntClosure do
      if isDefinedInModPrefix env [`Mathlib.NumberTheory.LSeries.WeakPNT] c && isBannedC3 env c then
        caughtWeakPnt := true
    if !caughtWeakPnt then
      failAudit s!"Positive-control self-check FAILED: `{weakPntRoot}` did NOT trigger the C3 `WeakPNT` module detector"

  -- Positive Control 4: `PiTower.FiveExponentialsTheorem.pi_three_value_of_fiveExponentials`
  -- MUST trigger the `Rule C4` conditional-type detector (`PiTower.FiveExponentialsTheorem.FiveExponentialsStatement`).
  let fiveExpRoot := `PiTower.FiveExponentialsTheorem.pi_three_value_of_fiveExponentials
  if (env.find? fiveExpRoot).isNone then
    failAudit s!"Positive-control root `{fiveExpRoot}` missing from environment"
  let fiveExpTypeClosure := collectTypeTransitiveConsts env fiveExpRoot
  let mut caughtFiveExp := false
  for c in fiveExpTypeClosure do
    if c == `PiTower.FiveExponentialsTheorem.FiveExponentialsStatement && isBannedC4 env c then
      caughtFiveExp := true
  if !caughtFiveExp then
    failAudit s!"Positive-control self-check FAILED: `collectTypeTransitiveConsts env {fiveExpRoot}` did NOT detect `PiTower.FiveExponentialsTheorem.FiveExponentialsStatement`"

def runAudit : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `PiTower }] {} 0
  let modNames := env.header.moduleNames

  -- Discover exact case-sensitive `PiTower/Verified/*.lean` modules on disk
  let verifiedDir : System.FilePath := "PiTower/Verified"
  if !(← verifiedDir.pathExists) then
    failAudit "Directory PiTower/Verified does not exist (run from pitower/formal_lean/)"
  let entries ← verifiedDir.readDir
  let mut diskVerifiedSet : Std.HashSet Name := {}
  let mut diskVerifiedList : Array Name := #[]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      let stem := (System.FilePath.mk entry.fileName).fileStem.getD ""
      let expectedMod := (`PiTower.Verified).str stem
      diskVerifiedSet := diskVerifiedSet.insert expectedMod
      diskVerifiedList := diskVerifiedList.push expectedMod
      if !modNames.contains expectedMod then
        failAudit s!"Verified file on disk PiTower/Verified/{entry.fileName} ({expectedMod}) is NOT imported by PiTower.lean"

  if diskVerifiedList.isEmpty then
    failAudit "Zero .lean files found in PiTower/Verified/"

  -- Strict module whitelist + zero metaprogramming imports in `PiTower.Verified.*`
  let mut verifiedModIndices : Array ModuleIdx := #[]
  let mut allPiTowerModIndices : Array ModuleIdx := #[]
  let mut extImports : Array Import := #[]
  let mut extImportSeen : Std.HashSet Name := {}
  let mut modNameToIdx : Std.HashMap Name ModuleIdx := {}
  let mut idx : Nat := 0
  for mName in modNames do
    let mIdx : ModuleIdx := idx
    modNameToIdx := modNameToIdx.insert mName mIdx
    if mName == `PiTower then
      allPiTowerModIndices := allPiTowerModIndices.push mIdx
      for imp in env.header.moduleData[idx]!.imports do
        if isForbiddenMetaImport imp.module then
          failAudit s!"Root module PiTower.lean has forbidden metaprogramming import `{imp.module}`"
        if isAllowedExternalMod imp.module && !extImportSeen.contains imp.module then
          extImportSeen := extImportSeen.insert imp.module
          extImports := extImports.push imp
    else if diskVerifiedSet.contains mName then
      verifiedModIndices := verifiedModIndices.push mIdx
      allPiTowerModIndices := allPiTowerModIndices.push mIdx
      for imp in env.header.moduleData[idx]!.imports do
        if isForbiddenMetaImport imp.module then
          failAudit s!"Verified module `{mName}` has forbidden metaprogramming import `{imp.module}`"
        if isAllowedExternalMod imp.module && !extImportSeen.contains imp.module then
          extImportSeen := extImportSeen.insert imp.module
          extImports := extImports.push imp
    else if !isAllowedExternalMod mName then
      failAudit s!"Unauthorized module `{mName}` loaded in PiTower environment (only exact PiTower.Verified/*.lean files on disk and external Mathlib deps are permitted)"
    idx := idx + 1

  -- Module-indexed `collectAxioms` + declaration kind/safety audit + gather constants for C++ kernel replay
  let verifiedIdxSet : Std.HashSet ModuleIdx := Std.HashSet.ofArray verifiedModIndices
  let mut auditedCount : Nat := 0
  let mut verifiedDeclList : Array (Name × Name) := #[]
  let mut badDecls : Array String := #[]
  let mut toReplay : Std.HashMap Name ConstantInfo := {}
  for modIdx in allPiTowerModIndices do
    let mName := modNames[modIdx.toNat]!
    for cInfo in env.header.moduleData[modIdx.toNat]!.constants do
      let declName := cInfo.name
      match cInfo with
      | .axiomInfo _ =>
        badDecls := badDecls.push s!"{declName} (in {mName}) is a forbidden `axiom` declaration"
      | .opaqueInfo _ =>
        badDecls := badDecls.push s!"{declName} (in {mName}) is a forbidden `opaque` declaration"
      | .quotInfo _ =>
        badDecls := badDecls.push s!"{declName} (in {mName}) is a forbidden `quot` primitive"
      | .defnInfo dVal =>
        if dVal.safety != .safe then
          if !isAllowedCompilerNonSafeHelper env declName then
            badDecls := badDecls.push s!"{declName} (in {mName}) has non-safe DefinitionSafety"
        else
          toReplay := toReplay.insert declName cInfo
      | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
        toReplay := toReplay.insert declName cInfo

      if verifiedIdxSet.contains modIdx then
        auditedCount := auditedCount + 1
        verifiedDeclList := verifiedDeclList.push (declName, mName)

  let reachableAxioms := collectAxiomsUnion env (verifiedDeclList.map Prod.fst)
  if reachableAxioms.any (fun ax => !allowedAxioms.contains ax) then
    for (declName, mName) in verifiedDeclList do
      let axs := collectDeclAxioms env declName
      for ax in axs do
        if !allowedAxioms.contains ax then
          badDecls := badDecls.push s!"{declName} (in {mName}) uses forbidden axiom `{ax}`"

  if auditedCount == 0 then
    failAudit "Audited declaration count across PiTower.Verified.* is 0"

  if !badDecls.isEmpty then
    for msg in badDecls do
      IO.eprintln s!"  - {msg}"
    failAudit s!"Found {badDecls.size} forbidden axiom or unsafe/opaque declaration(s) in PiTower.Verified.*"

  -- Full in-process C++ Kernel Replay (`Lean.Kernel.Environment.replay`) onto clean external-only `baseEnv`
  -- Replayed in module topological order (`allPiTowerModIndices` follows `env.header.moduleNames`),
  -- blocking `run_cmd` / `addDeclCore ... (doCheck := false)` and circular self-references in ~20s!
  let baseEnv ← Lean.importModules extImports {} 0
  for (declName, cInfo) in toReplay do
    if let some baseInfo := baseEnv.find? declName then
      match cInfo, baseInfo with
      | .thmInfo cThm, .thmInfo bThm =>
        if cThm.levelParams == bThm.levelParams then
          if cThm.type == bThm.type then
            pure () -- exact syntactic match on benign realized Mathlib equation lemma
          else
            match Kernel.isDefEq baseEnv {} cThm.type bThm.type with
            | .ok true => pure () -- benign realized Mathlib equation lemma already verified in `baseEnv`
            | _ => failAudit s!"PiTower theorem `{declName}` collides with external declaration of different type"
        else
          failAudit s!"PiTower theorem `{declName}` collides with external declaration of different universe parameters"
      | _, _ =>
        failAudit s!"PiTower declaration `{declName}` collides with an external base-environment declaration"

  let mut kEnv := baseEnv.toKernelEnv
  let mut replayedNames : Std.HashSet Name := {}
  for modIdx in allPiTowerModIndices do
    let mName := modNames[modIdx.toNat]!
    let mut modReplay : Std.HashMap Name ConstantInfo := {}
    for cInfo in env.header.moduleData[modIdx.toNat]!.constants do
      let declName := cInfo.name
      if toReplay.contains declName && !replayedNames.contains declName && (baseEnv.find? declName).isNone then
        modReplay := modReplay.insert declName cInfo
    if !modReplay.isEmpty then
      kEnv ←
        try
          Lean.Kernel.Environment.replay modReplay kEnv
        catch ex =>
          failAudit s!"C++ Kernel Replay (`Lean.Kernel.Environment.replay`) REJECTED `{mName}`: {ex.toString}"
      for (n, _) in modReplay do
        replayedNames := replayedNames.insert n
  let replayedEnv := Environment.ofKernelEnv kEnv

  -- Canonical O1 & O3 manifest check when `../contracts/frozen_round3.json` exists
  let manifestPath : System.FilePath := "../contracts/frozen_round3.json"
  let mut verifiedProvedIds : Array String := #[]
  let mut verifiedProvedWitnesses : Array String := #[]
  if ← manifestPath.pathExists then
    let raw ← IO.FS.readFile manifestPath
    let json ← match Json.parse raw with
      | .ok j => pure j
      | .error err => failAudit s!"Failed to parse ../contracts/frozen_round3.json: {err}"

    let frozenModName := `PiTower.Verified.FrozenRound3
    let checkModName := `PiTower.Verified.FrozenRound3Check
    let some frozenModIdx := modNameToIdx[frozenModName]?
      | failAudit "frozen_round3.json exists, so PiTower.Verified.FrozenRound3 MUST be imported by PiTower.lean"
    let some checkModIdx := modNameToIdx[checkModName]?
      | failAudit "frozen_round3.json exists, so PiTower.Verified.FrozenRound3Check MUST be imported by PiTower.lean"

    -- Verify `FrozenRound3.lean` imports Mathlib ONLY (zero `PiTower.*` imports)
    let frozenModData := env.header.moduleData[frozenModIdx.toNat]!
    for imp in frozenModData.imports do
      if !isAllowedDirectImportForFrozen imp.module then
        failAudit s!"FrozenRound3.lean has non-Mathlib direct import `{imp.module}` (O1 requires Mathlib-only imports)"

    let targetsJson ← match json.getObjValAs? (Array Json) "targets" with
      | .ok arr => pure arr
      | .error err => failAudit s!"frozen_round3.json missing `targets` array: {err}"

    let mut allowedCheckDecls : Std.HashSet Name := {}
    for item in targetsJson do
      let tid ← match item.getObjValAs? String "id" with
        | .ok s => pure s
        | .error err => failAudit s!"Target missing `id`: {err}"
      let evClass ← match item.getObjValAs? String "evidence_class" with
        | .ok s => pure s
        | .error err => failAudit s!"Target {tid} missing `evidence_class`: {err}"
      let status ← match item.getObjValAs? String "status" with
        | .ok s => pure s
        | .error err => failAudit s!"Target {tid} missing `status`: {err}"

      if evClass == "Lean kernel" && status != "staged_freeze" then
        let tFullName := (`PiTower.FrozenRound3).str s!"T_{tid}"
        if env.const2ModIdx[tFullName]? != some frozenModIdx then
          failAudit s!"Lean target {tid} (status={status}) missing exact `def {tFullName} : Prop` in FrozenRound3.lean"
        let some tInfo := replayedEnv.find? tFullName
          | failAudit s!"Declaration {tFullName} missing from C++-replayed kernel environment"
        match tInfo with
        | .defnInfo dVal =>
          match Kernel.isDefEq replayedEnv {} dVal.type (.sort .zero) with
          | .ok true => pure ()
          | _ => failAudit s!"{tFullName} in FrozenRound3.lean does not have type `Prop`"
        | _ => failAudit s!"{tFullName} in FrozenRound3.lean must be a `def`"

        if status == "proved" then
          let fFullName := (`PiTower.FrozenRound3).str s!"frozen_{tid}"
          allowedCheckDecls := allowedCheckDecls.insert fFullName
          if env.const2ModIdx[fFullName]? != some checkModIdx then
            failAudit s!"Proved Lean target {tid} missing exact `theorem {fFullName}` in FrozenRound3Check.lean"
          let some fInfo := replayedEnv.find? fFullName
            | failAudit s!"Declaration {fFullName} missing from C++-replayed kernel environment"
          match fInfo with
          | .thmInfo thmVal =>
            let expectedType := mkConst tFullName []
            match Kernel.isDefEq replayedEnv {} thmVal.type expectedType with
            | .ok true =>
              verifiedProvedIds := verifiedProvedIds.push tid
            | .ok false =>
              failAudit s!"Type mismatch: {fFullName} is not kernel-defeq to `{tFullName}`"
            | .error _ =>
              failAudit s!"Kernel exception while checking {fFullName} : {tFullName}"
          | _ => failAudit s!"{fFullName} in FrozenRound3Check.lean must be a `theorem`"

    -- Ensure `FrozenRound3Check.lean` defines NO extra constants outside `allowedCheckDecls` (+ their compiler aux helpers)
    for cInfo in env.header.moduleData[checkModIdx.toNat]!.constants do
      let declName := cInfo.name
      if !allowedCheckDecls.contains declName && !isCompilerAuxChildOf allowedCheckDecls declName then
        failAudit s!"FrozenRound3Check.lean defines unauthorized declaration `{declName}` (only `PiTower.FrozenRound3.frozen_<id>` for `proved` targets are allowed)"

    -- Verify `o3_witnesses` array when present
    if let .ok witArr := json.getObjValAs? (Array Json) "o3_witnesses" then
      let o3ModIdx? := modNameToIdx[`PiTower.Verified.O3Witnesses]?
      for witem in witArr do
        let wname ← match witem.getObjValAs? String "name" with
          | .ok s => pure s
          | .error err => failAudit s!"O3 witness missing `name`: {err}"
        let wstatus ← match witem.getObjValAs? String "status" with
          | .ok s => pure s
          | .error err => failAudit s!"O3 witness {wname} missing `status`: {err}"
        let wDefName := (`PiTower.FrozenRound3).str wname
        if env.const2ModIdx[wDefName]? != some frozenModIdx then
          failAudit s!"O3 witness `{wname}` missing exact `def {wDefName} : Prop` in FrozenRound3.lean"
        let some wDefInfo := replayedEnv.find? wDefName
          | failAudit s!"{wDefName} missing from C++-replayed kernel environment"
        match wDefInfo with
        | .defnInfo dVal =>
          match Kernel.isDefEq replayedEnv {} dVal.type (.sort .zero) with
          | .ok true => pure ()
          | _ => failAudit s!"{wDefName} does not have type `Prop`"
        | _ => failAudit s!"{wDefName} in FrozenRound3.lean must be a `def`"

        if wstatus == "proved" then
          let some o3ModIdx := o3ModIdx?
            | failAudit s!"O3 witness `{wname}` is `proved`, so PiTower.Verified.O3Witnesses MUST be imported"
          let wThmName := (`PiTower.O3Witnesses).str s!"o3_{wname}"
          if env.const2ModIdx[wThmName]? != some o3ModIdx then
            failAudit s!"Proved O3 witness `{wname}` missing exact `theorem {wThmName}` in O3Witnesses.lean"
          let some wThmInfo := replayedEnv.find? wThmName
            | failAudit s!"{wThmName} missing from C++-replayed kernel environment"
          match wThmInfo with
          | .thmInfo thmVal =>
            match Kernel.isDefEq replayedEnv {} thmVal.type (mkConst wDefName []) with
            | .ok true => verifiedProvedWitnesses := verifiedProvedWitnesses.push wname
            | _ => failAudit s!"{wThmName} type is not kernel-defeq to {wDefName}"
          | _ => failAudit s!"{wThmName} in O3Witnesses.lean must be a `theorem`"

  -- Canonical O1 & O3 manifest check for Round 4 when `../contracts/frozen_round4.json` exists
  let manifestR4Path : System.FilePath := "../contracts/frozen_round4.json"
  let mut verifiedR4ProvedIds : Array String := #[]
  let mut verifiedR4ProvedWitnesses : Array String := #[]
  if ← manifestR4Path.pathExists then
    let raw4 ← IO.FS.readFile manifestR4Path
    let json4 ← match Json.parse raw4 with
      | .ok j => pure j
      | .error err => failAudit s!"Failed to parse ../contracts/frozen_round4.json: {err}"

    let frozen4ModName := `PiTower.Verified.FrozenRound4
    let check4ModName := `PiTower.Verified.FrozenRound4Check
    let some frozen4ModIdx := modNameToIdx[frozen4ModName]?
      | failAudit "frozen_round4.json exists, so PiTower.Verified.FrozenRound4 MUST be imported by PiTower.lean"
    let some check4ModIdx := modNameToIdx[check4ModName]?
      | failAudit "frozen_round4.json exists, so PiTower.Verified.FrozenRound4Check MUST be imported by PiTower.lean"

    let frozen4ModData := env.header.moduleData[frozen4ModIdx.toNat]!
    for imp in frozen4ModData.imports do
      if !isAllowedDirectImportForFrozen imp.module then
        failAudit s!"FrozenRound4.lean has non-Mathlib direct import `{imp.module}` (O1 requires Mathlib-only imports)"

    let targets4Json ← match json4.getObjValAs? (Array Json) "targets" with
      | .ok arr => pure arr
      | .error err => failAudit s!"frozen_round4.json missing `targets` array: {err}"

    let mut allowedCheck4Decls : Std.HashSet Name := {}
    for item in targets4Json do
      let tid ← match item.getObjValAs? String "id" with
        | .ok s => pure s
        | .error err => failAudit s!"R4 Target missing `id`: {err}"
      let evClass ← match item.getObjValAs? String "evidence_class" with
        | .ok s => pure s
        | .error err => failAudit s!"R4 Target {tid} missing `evidence_class`: {err}"
      let status ← match item.getObjValAs? String "status" with
        | .ok s => pure s
        | .error err => failAudit s!"R4 Target {tid} missing `status`: {err}"

      if evClass == "Lean kernel" && status != "staged_freeze" then
        let tFullName := (`PiTower.FrozenRound4).str s!"T_{tid}"
        if env.const2ModIdx[tFullName]? != some frozen4ModIdx then
          failAudit s!"R4 Lean target {tid} (status={status}) missing exact `def {tFullName} : Prop` in FrozenRound4.lean"
        let some tInfo := replayedEnv.find? tFullName
          | failAudit s!"Declaration {tFullName} missing from C++-replayed kernel environment"
        match tInfo with
        | .defnInfo dVal =>
          match Kernel.isDefEq replayedEnv {} dVal.type (.sort .zero) with
          | .ok true => pure ()
          | _ => failAudit s!"{tFullName} in FrozenRound4.lean does not have type `Prop`"
        | _ => failAudit s!"{tFullName} in FrozenRound4.lean must be a `def`"

        if status == "proved" then
          let fFullName := (`PiTower.FrozenRound4).str s!"frozen_{tid}"
          allowedCheck4Decls := allowedCheck4Decls.insert fFullName
          if env.const2ModIdx[fFullName]? != some check4ModIdx then
            failAudit s!"Proved R4 Lean target {tid} missing exact `theorem {fFullName}` in FrozenRound4Check.lean"
          let some fInfo := replayedEnv.find? fFullName
            | failAudit s!"Declaration {fFullName} missing from C++-replayed kernel environment"
          match fInfo with
          | .thmInfo thmVal =>
            let expectedType := mkConst tFullName []
            match Kernel.isDefEq replayedEnv {} thmVal.type expectedType with
            | .ok true =>
              verifiedR4ProvedIds := verifiedR4ProvedIds.push tid
            | .ok false =>
              failAudit s!"Type mismatch: {fFullName} is not kernel-defeq to `{tFullName}`"
            | .error _ =>
              failAudit s!"Kernel exception while checking {fFullName} : {tFullName}"
          | _ => failAudit s!"{fFullName} in FrozenRound4Check.lean must be a `theorem`"

    for cInfo in env.header.moduleData[check4ModIdx.toNat]!.constants do
      let declName := cInfo.name
      if !allowedCheck4Decls.contains declName && !isCompilerAuxChildOf allowedCheck4Decls declName then
        failAudit s!"FrozenRound4Check.lean defines unauthorized declaration `{declName}`"

    if let .ok wit4Arr := json4.getObjValAs? (Array Json) "o3_witnesses" then
      let o3Mod4Idx? := modNameToIdx[`PiTower.Verified.O3WitnessesRound4]?
      for witem in wit4Arr do
        let wname ← match witem.getObjValAs? String "name" with
          | .ok s => pure s
          | .error err => failAudit s!"R4 O3 witness missing `name`: {err}"
        let wstatus ← match witem.getObjValAs? String "status" with
          | .ok s => pure s
          | .error err => failAudit s!"R4 O3 witness {wname} missing `status`: {err}"
        let wDefName := (`PiTower.FrozenRound4).str wname
        if env.const2ModIdx[wDefName]? != some frozen4ModIdx then
          failAudit s!"R4 O3 witness `{wname}` missing exact `def {wDefName} : Prop` in FrozenRound4.lean"
        let some wDefInfo := replayedEnv.find? wDefName
          | failAudit s!"{wDefName} missing from C++-replayed kernel environment"
        match wDefInfo with
        | .defnInfo dVal =>
          match Kernel.isDefEq replayedEnv {} dVal.type (.sort .zero) with
          | .ok true => pure ()
          | _ => failAudit s!"{wDefName} does not have type `Prop`"
        | _ => failAudit s!"{wDefName} in FrozenRound4.lean must be a `def`"

        if wstatus == "proved" then
          let some o3Mod4Idx := o3Mod4Idx?
            | failAudit s!"R4 O3 witness `{wname}` is `proved`, so PiTower.Verified.O3WitnessesRound4 MUST be imported"
          let wThmName := (`PiTower.O3WitnessesRound4).str s!"o3_{wname}"
          if env.const2ModIdx[wThmName]? != some o3Mod4Idx then
            failAudit s!"Proved R4 O3 witness `{wname}` missing exact `theorem {wThmName}` in O3WitnessesRound4.lean"
          let some wThmInfo := replayedEnv.find? wThmName
            | failAudit s!"{wThmName} missing from C++-replayed kernel environment"
          match wThmInfo with
          | .thmInfo thmVal =>
            match Kernel.isDefEq replayedEnv {} thmVal.type (mkConst wDefName []) with
            | .ok true => verifiedR4ProvedWitnesses := verifiedR4ProvedWitnesses.push wname
            | _ => failAudit s!"{wThmName} type is not kernel-defeq to {wDefName}"
          | _ => failAudit s!"{wThmName} in O3WitnessesRound4.lean must be a `theorem`"

  -- Canonical O1 & O3 manifest check for Round 5 when `../contracts/frozen_round5.json` exists
  let manifestR5Path : System.FilePath := "../contracts/frozen_round5.json"
  let mut verifiedR5ProvedIds : Array String := #[]
  let mut verifiedR5ProvedWitnesses : Array String := #[]
  if ← manifestR5Path.pathExists then
    let raw5 ← IO.FS.readFile manifestR5Path
    let json5 ← match Json.parse raw5 with
      | .ok j => pure j
      | .error err => failAudit s!"Failed to parse ../contracts/frozen_round5.json: {err}"

    let frozen5ModName := `PiTower.Verified.FrozenRound5
    let check5ModName := `PiTower.Verified.FrozenRound5Check
    let some frozen5ModIdx := modNameToIdx[frozen5ModName]?
      | failAudit "frozen_round5.json exists, so PiTower.Verified.FrozenRound5 MUST be imported by PiTower.lean"
    let some check5ModIdx := modNameToIdx[check5ModName]?
      | failAudit "frozen_round5.json exists, so PiTower.Verified.FrozenRound5Check MUST be imported by PiTower.lean"

    let frozen5ModData := env.header.moduleData[frozen5ModIdx.toNat]!
    for imp in frozen5ModData.imports do
      if !isAllowedDirectImportForFrozen imp.module then
        failAudit s!"FrozenRound5.lean has non-Mathlib direct import `{imp.module}` (O1 requires Mathlib-only imports)"

    let targets5Json ← match json5.getObjValAs? (Array Json) "targets" with
      | .ok arr => pure arr
      | .error err => failAudit s!"frozen_round5.json missing `targets` array: {err}"

    let mut allowedCheck5Decls : Std.HashSet Name := {}
    for item in targets5Json do
      let tid ← match item.getObjValAs? String "id" with
        | .ok s => pure s
        | .error err => failAudit s!"R5 Target missing `id`: {err}"
      let evClass ← match item.getObjValAs? String "evidence_class" with
        | .ok s => pure s
        | .error err => failAudit s!"R5 Target {tid} missing `evidence_class`: {err}"
      let status ← match item.getObjValAs? String "status" with
        | .ok s => pure s
        | .error err => failAudit s!"R5 Target {tid} missing `status`: {err}"

      if evClass == "Lean kernel" && status != "staged_freeze" then
        let tFullName := (`PiTower.FrozenRound5).str s!"T_{tid}"
        if env.const2ModIdx[tFullName]? != some frozen5ModIdx then
          failAudit s!"R5 Lean target {tid} (status={status}) missing exact `def {tFullName} : Prop` in FrozenRound5.lean"
        let some tInfo := replayedEnv.find? tFullName
          | failAudit s!"Declaration {tFullName} missing from C++-replayed kernel environment"
        match tInfo with
        | .defnInfo dVal =>
          match Kernel.isDefEq replayedEnv {} dVal.type (.sort .zero) with
          | .ok true => pure ()
          | _ => failAudit s!"{tFullName} in FrozenRound5.lean does not have type `Prop`"
        | _ => failAudit s!"{tFullName} in FrozenRound5.lean must be a `def`"

        if status == "proved" then
          let fFullName := (`PiTower.FrozenRound5).str s!"frozen_{tid}"
          allowedCheck5Decls := allowedCheck5Decls.insert fFullName
          if env.const2ModIdx[fFullName]? != some check5ModIdx then
            failAudit s!"Proved R5 Lean target {tid} missing exact `theorem {fFullName}` in FrozenRound5Check.lean"
          let some fInfo := replayedEnv.find? fFullName
            | failAudit s!"Declaration {fFullName} missing from C++-replayed kernel environment"
          match fInfo with
          | .thmInfo thmVal =>
            let expectedType := mkConst tFullName []
            match Kernel.isDefEq replayedEnv {} thmVal.type expectedType with
            | .ok true =>
              verifiedR5ProvedIds := verifiedR5ProvedIds.push tid
            | .ok false =>
              failAudit s!"Type mismatch: {fFullName} is not kernel-defeq to `{tFullName}`"
            | .error _ =>
              failAudit s!"Kernel exception while checking {fFullName} : {tFullName}"
          | _ => failAudit s!"{fFullName} in FrozenRound5Check.lean must be a `theorem`"

    for cInfo in env.header.moduleData[check5ModIdx.toNat]!.constants do
      let declName := cInfo.name
      if !allowedCheck5Decls.contains declName && !isCompilerAuxChildOf allowedCheck5Decls declName then
        failAudit s!"FrozenRound5Check.lean defines unauthorized declaration `{declName}`"

    if let .ok wit5Arr := json5.getObjValAs? (Array Json) "o3_witnesses" then
      let o3Mod5Idx? := modNameToIdx[`PiTower.Verified.O3WitnessesRound5]?
      for witem in wit5Arr do
        let wname ← match witem.getObjValAs? String "name" with
          | .ok s => pure s
          | .error err => failAudit s!"R5 O3 witness missing `name`: {err}"
        let wstatus ← match witem.getObjValAs? String "status" with
          | .ok s => pure s
          | .error err => failAudit s!"R5 O3 witness {wname} missing `status`: {err}"
        let wDefName := (`PiTower.FrozenRound5).str wname
        if env.const2ModIdx[wDefName]? != some frozen5ModIdx then
          failAudit s!"R5 O3 witness `{wname}` missing exact `def {wDefName} : Prop` in FrozenRound5.lean"
        let some wDefInfo := replayedEnv.find? wDefName
          | failAudit s!"{wDefName} missing from C++-replayed kernel environment"
        match wDefInfo with
        | .defnInfo dVal =>
          match Kernel.isDefEq replayedEnv {} dVal.type (.sort .zero) with
          | .ok true => pure ()
          | _ => failAudit s!"{wDefName} does not have type `Prop`"
        | _ => failAudit s!"{wDefName} in FrozenRound5.lean must be a `def`"

        if wstatus == "proved" then
          let some o3Mod5Idx := o3Mod5Idx?
            | failAudit s!"R5 O3 witness `{wname}` is `proved`, so PiTower.Verified.O3WitnessesRound5 MUST be imported"
          let wThmName := (`PiTower.O3WitnessesRound5).str s!"o3_{wname}"
          if env.const2ModIdx[wThmName]? != some o3Mod5Idx then
            failAudit s!"Proved R5 O3 witness `{wname}` missing exact `theorem {wThmName}` in O3WitnessesRound5.lean"
          let some wThmInfo := replayedEnv.find? wThmName
            | failAudit s!"{wThmName} missing from C++-replayed kernel environment"
          match wThmInfo with
          | .thmInfo thmVal =>
            match Kernel.isDefEq replayedEnv {} thmVal.type (mkConst wDefName []) with
            | .ok true => verifiedR5ProvedWitnesses := verifiedR5ProvedWitnesses.push wname
            | _ => failAudit s!"{wThmName} type is not kernel-defeq to {wDefName}"
          | _ => failAudit s!"{wThmName} in O3WitnessesRound5.lean must be a `theorem`"

  -- Mechanical Transitive Constant-Closure Clean-Room Rules (`C1`, `C2`, `C3`, `C4`) & Positive Controls
  let mut uClean : Std.HashSet Name := {}
  uClean ← verifyCleanRoomRule env "Rule C2 (HolonomyAndZetaNoFourierPiSq)" isBannedC2 c2MandatoryRoots c2StagedRoots uClean
  uClean ← verifyCleanRoomRule env "Rule C3b (NoShortcutHermiteLindemannLog)"
    isBannedHermiteLindemannLog logMandatoryRoots logStagedRoots uClean
  uClean ← verifyCleanRoomRule env "Rule C1 (NoShortcutPi)" isBannedC1 c1MandatoryRoots c1StagedRoots uClean
  uClean ← verifyCleanRoomRule env "Rule C3 (PntFree)" isBannedC3 c3MandatoryRoots c3StagedRoots uClean
  verifyTypeCleanRoomRule env "Rule C4 (UnconditionalTypeFreeOfConjectures)" isBannedC4
    (c4MandatoryRoots ++ c1MandatoryRoots ++ c2MandatoryRoots ++ c3MandatoryRoots ++ logMandatoryRoots)
    (c4StagedRoots ++ c1StagedRoots ++ c2StagedRoots ++ c3StagedRoots ++ logStagedRoots)
  runClosurePositiveControls env uClean

  let sortedProved := verifiedProvedIds.qsort (· < ·)
  let sortedWits := verifiedProvedWitnesses.qsort (· < ·)
  let sortedR4Proved := verifiedR4ProvedIds.qsort (· < ·)
  let sortedR4Wits := verifiedR4ProvedWitnesses.qsort (· < ·)
  let sortedR5Proved := verifiedR5ProvedIds.qsort (· < ·)
  let sortedR5Wits := verifiedR5ProvedWitnesses.qsort (· < ·)
  IO.println s!"[GATE 5 PASS] Audited {auditedCount} declarations across {diskVerifiedList.size} Verified modules; strict module/meta whitelist passed; zero forbidden axioms."
  IO.println s!"GATE5_VERIFIED_PROVED_IDS_JSON={(Json.arr (sortedProved.map Json.str)).compress}"
  IO.println s!"GATE5_VERIFIED_WITNESSES_JSON={(Json.arr (sortedWits.map Json.str)).compress}"
  IO.println s!"GATE5_VERIFIED_R4_PROVED_IDS_JSON={(Json.arr (sortedR4Proved.map Json.str)).compress}"
  IO.println s!"GATE5_VERIFIED_R4_WITNESSES_JSON={(Json.arr (sortedR4Wits.map Json.str)).compress}"
  IO.println s!"GATE5_VERIFIED_R5_PROVED_IDS_JSON={(Json.arr (sortedR5Proved.map Json.str)).compress}"
  IO.println s!"GATE5_VERIFIED_R5_WITNESSES_JSON={(Json.arr (sortedR5Wits.map Json.str)).compress}"

#eval runAudit
