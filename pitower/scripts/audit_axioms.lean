import Lean

/-!
# Gate 5: Lean Environment, Axiom, Import & Frozen Manifest Audit (`scripts/audit_axioms.lean`)

Executed from `pitower/formal_lean/` via:
  `lake env lean ../scripts/audit_axioms.lean`

Verifies inside the compiled Lean `Environment`:
1. Every `.lean` file on disk in `PiTower/Verified/` is transitively imported by `PiTower.lean`.
2. Zero `PiTower.Staging` / `PiTower.Staging.*` modules appear anywhere in `env.header.moduleNames`
   (closing guillemet and transitive import bypasses).
3. Enumerating declarations **by module** (`env.const2ModIdx`) across all `PiTower.Verified.*` modules,
   `auditedCount > 0`, and every declaration uses ONLY standard axioms
   `[propext, Classical.choice, Quot.sound]`.
4. When `../contracts/frozen_round3.json` exists:
   - `PiTower.Verified.FrozenRound3` and `PiTower.Verified.FrozenRound3Check` are loaded;
   - `PiTower.Verified.FrozenRound3` directly imports ONLY `Init` / `Lean` / `Std` / `Batteries` / `Mathlib`
     modules (zero `PiTower.*` imports);
   - Every non-`staged_freeze` Lean target `<id>` has a `def T_<id> : Prop` defined in
     `PiTower.Verified.FrozenRound3`;
   - Every `status == "proved"` Lean target `<id>` has a `theorem frozen_<id>` defined in
     `PiTower.Verified.FrozenRound3Check` whose type is kernel-definitionally equal
     (`Lean.Kernel.isDefEq`) to `T_<id>`, and `FrozenRound3Check` defines no `frozen_*` theorems
     outside the manifest's `proved` set.
-/

open Lean

instance : MonadEnv (ReaderT Environment Id) where
  getEnv := read
  modifyEnv _ := pure ()

private def collectDeclAxioms (env : Environment) (declName : Name) : Array Name :=
  Id.run <| ReaderT.run (Lean.collectAxioms declName) env

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def isAllowedDirectImportForFrozen (modName : Name) : Bool :=
  modName == `Init ||
  (`Init).isPrefixOf modName ||
  modName == `Std ||
  (`Std).isPrefixOf modName ||
  modName == `Batteries ||
  (`Batteries).isPrefixOf modName ||
  modName == `Mathlib ||
  (`Mathlib).isPrefixOf modName

private def failAudit (msg : String) : IO α := do
  IO.eprintln s!"[GATE 5 FAIL] {msg}"
  IO.Process.exit 1

def runAudit : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `PiTower }] {} 0

  let modNames := env.header.moduleNames

  -- (c) Zero `PiTower.Staging.*` modules in `env.header.moduleNames`
  for modName in modNames do
    if modName == `PiTower.Staging || (`PiTower.Staging).isPrefixOf modName then
      failAudit s!"Forbidden Staging module imported into environment: {modName}"

  -- (b) Every `PiTower/Verified/*.lean` file on disk is transitively imported by `PiTower.lean`
  let verifiedDir : System.FilePath := "PiTower/Verified"
  if !(← verifiedDir.pathExists) then
    failAudit "Directory PiTower/Verified does not exist (run from pitower/formal_lean/)"
  let entries ← verifiedDir.readDir
  let mut diskVerifiedMods : Array Name := #[]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      let stem := (System.FilePath.mk entry.fileName).fileStem.getD ""
      let expectedMod := (`PiTower.Verified).str stem
      diskVerifiedMods := diskVerifiedMods.push expectedMod
      if !modNames.contains expectedMod then
        failAudit s!"Verified file on disk PiTower/Verified/{entry.fileName} ({expectedMod}) is NOT imported by PiTower.lean"

  if diskVerifiedMods.isEmpty then
    failAudit "Zero .lean files found in PiTower/Verified/"

  -- Build map/set of `PiTower.Verified.*` module indices
  let mut verifiedModIndices : Std.HashSet ModuleIdx := {}
  let mut modNameToIdx : Std.HashMap Name ModuleIdx := {}
  for h : idx in [0 : modNames.size] do
    let mName := modNames[idx]
    let mIdx : ModuleIdx := idx
    modNameToIdx := modNameToIdx.insert mName mIdx
    if (`PiTower.Verified).isPrefixOf mName && mName != `PiTower.Verified then
      verifiedModIndices := verifiedModIndices.insert mIdx

  if verifiedModIndices.isEmpty then
    failAudit "Zero PiTower.Verified.* modules found in env.header.moduleNames"

  -- (a) Module-indexed `collectAxioms` across all declarations in `PiTower.Verified.*`
  let mut auditedCount : Nat := 0
  let mut badDecls : Array String := #[]
  for (declName, modIdx) in env.const2ModIdx do
    if verifiedModIndices.contains modIdx then
      auditedCount := auditedCount + 1
      let axs := collectDeclAxioms env declName
      for ax in axs do
        if !allowedAxioms.contains ax then
          let mName := modNames[modIdx.toNat]!
          badDecls := badDecls.push s!"{declName} (in {mName}) uses forbidden axiom `{ax}`"

  if auditedCount == 0 then
    failAudit "Audited declaration count across PiTower.Verified.* is 0"

  if !badDecls.isEmpty then
    for msg in badDecls do
      IO.eprintln s!"  - {msg}"
    failAudit s!"Found {badDecls.size} forbidden axiom usage(s) in PiTower.Verified.*"

  -- (d) Frozen manifest verification when `../contracts/frozen_round3.json` is present
  let manifestPath : System.FilePath := "../contracts/frozen_round3.json"
  let mut verifiedProvedIds : Array String := #[]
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

    -- Index declarations defined in `FrozenRound3` and `FrozenRound3Check` by short tail name
    let mut frozenDefsByShort : Std.HashMap String Name := {}
    let mut checkThmsByShort : Std.HashMap String Name := {}
    for (declName, mIdx) in env.const2ModIdx do
      if mIdx == frozenModIdx then
        if let .str _ tail := declName then
          if tail.startsWith "T_" then
            frozenDefsByShort := frozenDefsByShort.insert tail declName
      if mIdx == checkModIdx then
        if let .str _ tail := declName then
          if tail.startsWith "frozen_" then
            checkThmsByShort := checkThmsByShort.insert tail declName

    let targetsJson ← match json.getObjValAs? (Array Json) "targets" with
      | .ok arr => pure arr
      | .error err => failAudit s!"frozen_round3.json missing `targets` array: {err}"

    let mut expectedCheckShorts : Std.HashSet String := {}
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

      if evClass == "Lean kernel" then
        if status != "staged_freeze" then
          let expectedTShort := s!"T_{tid}"
          let some tFullName := frozenDefsByShort[expectedTShort]?
            | failAudit s!"Lean target {tid} (status={status}) missing `def {expectedTShort} : Prop` in FrozenRound3.lean"
          let some tInfo := env.find? tFullName
            | failAudit s!"Declaration {tFullName} missing from environment"
          match tInfo with
          | .defnInfo dVal =>
            match Kernel.isDefEq env {} dVal.type (.sort .zero) with
            | .ok true => pure ()
            | _ => failAudit s!"{tFullName} in FrozenRound3.lean does not have type `Prop`"
          | _ => failAudit s!"{tFullName} in FrozenRound3.lean must be a `def`, not a theorem or axiom"

          if status == "proved" then
            let expectedFShort := s!"frozen_{tid}"
            expectedCheckShorts := expectedCheckShorts.insert expectedFShort
            let some fFullName := checkThmsByShort[expectedFShort]?
              | failAudit s!"Proved Lean target {tid} missing `theorem {expectedFShort}` in FrozenRound3Check.lean"
            let some fInfo := env.find? fFullName
              | failAudit s!"Declaration {fFullName} missing from environment"
            match fInfo with
            | .thmInfo thmVal =>
              let expectedType := mkConst tFullName []
              match Kernel.isDefEq env {} thmVal.type expectedType with
              | .ok true =>
                verifiedProvedIds := verifiedProvedIds.push tid
              | .ok false =>
                failAudit s!"Type mismatch: {fFullName} has type `{thmVal.type}`, which is not kernel-defeq to `{tFullName}`"
              | .error _ =>
                failAudit s!"Kernel exception while checking {fFullName} : {tFullName}"
            | _ => failAudit s!"{fFullName} in FrozenRound3Check.lean must be a `theorem`"

    -- Ensure `FrozenRound3Check.lean` has NO extra `frozen_*` theorems for unproved targets
    for (shortName, fullName) in checkThmsByShort do
      if !expectedCheckShorts.contains shortName then
        failAudit s!"FrozenRound3Check.lean defines `{fullName}`, which is NOT marked status == \"proved\" in frozen_round3.json"

  let sortedProved := verifiedProvedIds.qsort (· < ·)
  let jsonList := Json.arr (sortedProved.map Json.str)
  IO.println s!"[GATE 5 PASS] Audited {auditedCount} declarations across {diskVerifiedMods.size} Verified modules; zero forbidden axioms; zero Staging imports."
  IO.println s!"GATE5_VERIFIED_PROVED_IDS_JSON={jsonList.compress}"

#eval runAudit
