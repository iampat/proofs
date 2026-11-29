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

private def failAudit (msg : String) : IO α :=
  throw (IO.userError s!"[GATE 5 FAIL] {msg}")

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

  let sortedProved := verifiedProvedIds.qsort (· < ·)
  let sortedWits := verifiedProvedWitnesses.qsort (· < ·)
  let sortedR4Proved := verifiedR4ProvedIds.qsort (· < ·)
  let sortedR4Wits := verifiedR4ProvedWitnesses.qsort (· < ·)
  IO.println s!"[GATE 5 PASS] Audited {auditedCount} declarations across {diskVerifiedList.size} Verified modules; strict module/meta whitelist passed; zero forbidden axioms."
  IO.println s!"GATE5_VERIFIED_PROVED_IDS_JSON={(Json.arr (sortedProved.map Json.str)).compress}"
  IO.println s!"GATE5_VERIFIED_WITNESSES_JSON={(Json.arr (sortedWits.map Json.str)).compress}"
  IO.println s!"GATE5_VERIFIED_R4_PROVED_IDS_JSON={(Json.arr (sortedR4Proved.map Json.str)).compress}"
  IO.println s!"GATE5_VERIFIED_R4_WITNESSES_JSON={(Json.arr (sortedR4Wits.map Json.str)).compress}"

#eval runAudit
