import Lean

/-!
Proof-value dependence audit for the actual native projection, XOR, and
Bell reductions. Import the final module once and walk retained private
and public proof bodies. Pinned dependencies under other roots are
reported as boundaries; the separate axiom audit scans through them.
Run after the pinned native build:
`lake env lean --run Verification/ProjectionPCPProofRouteAudit.lean`.
-/

open Lean

namespace ProjectionPCPProofRouteAudit

private def banned : NameSet := .ofList [`sorryAx]

private def witness (preds : NameMap Name) (target : Name) : String := Id.run do
  let mut path := [target]
  let mut node := target
  for _ in [0:preds.size] do
    let some parent := preds.find? node | break
    path := parent :: path
    node := parent
  return " → ".intercalate (path.map toString)

private def moduleOf (env : Environment) (decl : Name) : IO Name := do
  let some idx := env.getModuleIdxFor? decl |
    throw (IO.userError s!"Cannot locate defining module for {decl}")
  let some moduleName := env.header.moduleNames[idx.toNat]? |
    throw (IO.userError s!"Invalid module index for {decl}")
  return moduleName

private def terminal : ConstantInfo → Bool
  | .axiomInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => true
  | _ => false

private def inspect (env : Environment) (root : Name) (expected : List Name) : IO Unit := do
  let mut todo := #[root]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut preds : NameMap Name := {}
  let mut boundaries : NameSet := {}
  let mut bodies := 0
  let mut n := 0
  while n < todo.size do
    let curr := todo[n]!
    n := n + 1
    if banned.contains curr then
      throw (IO.userError s!"Forbidden dependency: {witness preds curr}")
    let some info := env.find? curr |
      throw (IO.userError s!"No declaration found: {witness preds curr}")
    let modName ← moduleOf env curr
    if !((`Papers).isPrefixOf modName) then
      if curr == root then
        throw (IO.userError s!"Root must be defined inside the audited project: {curr}")
      boundaries := boundaries.insert modName
      continue
    match info.value? (allowOpaque := true) with
    | none =>
      if curr == root || !terminal info then
        throw (IO.userError s!"Missing proof value: {witness preds curr} (module {modName})")
      if let .axiomInfo _ := info then
        throw (IO.userError s!"Project axiom: {witness preds curr}")
    | some e =>
      bodies := bodies + 1
      for child in e.getUsedConstants do
        if !seen.contains child then
          seen := seen.insert child
          preds := preds.insert child curr
          todo := todo.push child
  IO.println s!"Root: {root}"
  IO.println s!"Checked {bodies} project bodies; visited {n} distinct declarations."
  IO.println s!"Pinned boundary modules: {" ".intercalate (boundaries.toList.map toString)}"
  let some info := env.find? root | throw (IO.userError "Root disappeared")
  let inType := info.type.getUsedConstantsAsSet
  for goal in expected do
    unless (preds.find? goal).isSome do
      let suffix := if inType.contains goal then " (found in root type only)" else ""
      throw (IO.userError s!"Required proof-body dependency not found: {goal}{suffix}")
    IO.println (witness preds goal)

end ProjectionPCPProofRouteAudit

def main (_args : List String) : IO Unit := do
  let pref := "Papers.LowTotalDegree."
  let hard := "ProjectionPCPManuscriptHardness."
  let fold := "ProjectionPCPFoldNativeHardness."
  let idx := "ProjectionPCPIndexedHardness."
  let cases : List (String × List String) := [
    ("exactEmitter", [
      "ProjectionPCPCompactEmitterGlue.compiled_perm_of_local",
      "ProjectionPCPCompactNativeDrawExact.formulaDraws_perm",
      "ProjectionPCPCompactNativePayloadExact.emitDraw_perm",
      "ProjectionPCPShortNativeTicketPermutation.semanticTickets_perm",
      "ProjectionPCPFieldBitNativeModulusCorrect.chosenModulus_is_field",
      "ProjectionPCPCompactNativeCounts.counts_exact"]),
    ("indexed_projection_npHard", [
      hard ++ "exactEmitter", idx ++ "emittedIndexed_correct",
      "ProjectionPCPCompactNativeModel.compact_perfect",
      "ProjectionPCPCompactNativeModel.compact_gap"]),
    ("indexed_projection_reduction", [
      idx ++ "takes_logarithmic_questions", idx ++ "emittedIndexed_correct",
      "ProjectionPCPCompactNativeSetup.compiledTickets_polytime"]),
    ("xor_npHard", [hard ++ "exactEmitter", fold ++ "xor_npHard_of_exact"]),
    ("bell_npHard", [hard ++ "exactEmitter", fold ++ "bell_npHard_of_exact"]),
    ("xor_additive", [hard ++ "exactEmitter", fold ++ "xor_additive_of_exact"]),
    ("xor_one_sided", [hard ++ "exactEmitter", fold ++ "xor_one_sided_of_exact"]),
    ("bell_additive", [hard ++ "exactEmitter", fold ++ "bell_additive_of_exact"]),
    ("bell_two_sided", [hard ++ "exactEmitter", fold ++ "bell_two_sided_of_exact"])]
  initSearchPath (← findSysroot)
  let moduleName := (pref ++ "ProjectionPCPManuscriptHardness").toName
  let env ← importModules #[{ module := moduleName }] {} (level := .private)
  for (endpoint, expected) in cases do
    let root := (pref ++ hard ++ endpoint).toName
    ProjectionPCPProofRouteAudit.inspect env root (expected.map (fun n => (pref ++ n).toName))
  IO.println "NATIVE SHORT-ANSWER HARDNESS DEPENDENCY AUDIT PASS"
