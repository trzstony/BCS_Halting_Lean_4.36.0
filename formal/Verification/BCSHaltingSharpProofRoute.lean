import Lean

/-!
Audit proof-value dependencies, separately from statement/type dependencies.

Run with `lake env lean --run Verification/RevisedTensorProofRoute.lean MODULE ROOT EXPECTED...`.
All names must be fully qualified. Run once per exported conclusion. The audit follows
private as well as public proof values in every project module under `Papers`; it stops
at explicitly reported pinned library boundaries. This is syntactic evidence and does
not replace inspection of the proof and its hypotheses.
-/

open Lean

namespace RevisedTensorProofRoute

private def banned : NameSet := .ofList [
  `sorryAx,
  `Papers.LowTotalDegree.RevisedTensor.weighted_one_vector,
  `Papers.LowTotalDegree.RevisedTensor.weighted_one_vector_faithful,
  `Papers.LowTotalDegree.EndToEnd.block,
  `Papers.LowTotalDegree.EndToEnd.line_soundness,
  `Papers.LowTotalDegree.EndToEnd.line_soundness_FS,
  `Papers.LowTotalDegree.EndToEnd.line_soundness_absolute,
  `Papers.LowTotalDegree.EndToEnd.mixed_line_soundness_absolute,
  `Papers.LowTotalDegree.EndToEnd.seeded_line_soundness_absolute,
  `Papers.LowTotalDegree.MixedBlock.soundness,
  `Papers.LowTotalDegree.MixedBlock.block,
  `Papers.LowTotalDegree.MixedBlock.density_predictor,
  `Papers.LowTotalDegree.MixedBlock.block_seeded,
  `Papers.LowTotalDegree.MixedBlock.line_seeded,
  `Papers.LowTotalDegree.MixedPurification.predictor,
  `Papers.LowTotalDegree.ExtendedBlock.predictor,
  `Papers.LowTotalDegree.EndToEnd.block_predictor,
  `Papers.LowTotalDegree.MixedBlock.line_soundness]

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

end RevisedTensorProofRoute

def main (args : List String) : IO Unit := do
  let moduleName :: root :: expected := args |
    throw (IO.userError "usage: RevisedTensorProofRoute.lean MODULE ROOT EXPECTED...")
  if expected.isEmpty then
    throw (IO.userError "Supply at least one required proof-value dependency.")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := moduleName.toName }] {} (level := .private)
  RevisedTensorProofRoute.inspect env root.toName (expected.map String.toName)
