import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Util.Path


/-! Run through `whole_project_audit.py`. This is an artifact audit, not a proof or
a comparison to the manuscript. It reads private as well as public declarations
and follows the actual constants in their types and values, including proofs. -/

open Lean

private def isAllowed (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def audit (manifest : System.FilePath) (summary : Option System.FilePath) : IO UInt32 := do
  let modules := (← IO.FS.lines manifest).filter (!·.isEmpty) |>.map String.toName
  if modules.isEmpty then throw <| IO.userError "empty project module list"
  let selected : Std.HashSet Name := modules.foldl (·.insert ·) {}
  unless selected.size == modules.size do throw <| IO.userError "duplicate manifest module"
  -- No extension or cached #print axioms summary is used. Load retained proof bodies.
  IO.eprintln s!"Loading private artifacts for {modules.size} selected modules..."
  let env ← importModules (modules.map fun m => { module := m }) {}
    (trustLevel := 0) (level := .private)
  IO.eprintln "Imported artifacts; finding project-owned declarations..."
  let checked := env.checked.get
  let loaded : Std.HashSet Name := env.header.moduleNames.foldl (·.insert ·) {}
  for m in modules do
    unless loaded.contains m do throw <| IO.userError s!"missing imported module {m}"

  let mut roots : Array Name := #[]
  let mut theorems := 0
  let mut definitions := 0
  let mut opaques := 0
  let mut localAxioms : Array Name := #[]
  let mut privateNames := 0
  let mut owningModules : Std.HashSet Name := {}
  let mut moduleCounts : Std.HashMap Name Nat := {}
  -- The private ModuleData tables are the source of every imported kernel constant.
  -- Restrict enumeration to selected tables, and still require ownership to prevent
  -- counting a declaration seen in multiple artifacts.
  for idx in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]!
    if selected.contains m then
      let data := env.header.moduleData[idx]!
      for n in data.constNames do
        if env.getModuleIdxFor? n == some idx then
          let some ci := checked.find? n |
            throw <| IO.userError s!"owned module declaration is missing: {n}"
          roots := roots.push n
          owningModules := owningModules.insert m
          let group := match m.components.drop 2 with
            | sub :: _ :: _ => sub
            | _ => `root
          moduleCounts := moduleCounts.insert group (moduleCounts.getD group 0 + 1)
          if isPrivateName n then privateNames := privateNames + 1
          match ci with
          | .axiomInfo _ => localAxioms := localAxioms.push n
          | .thmInfo _ => theorems := theorems + 1
          | .defnInfo _ => definitions := definitions + 1
          | .opaqueInfo _ => opaques := opaques + 1
          | _ => pure ()
  if roots.isEmpty then throw <| IO.userError "no project declarations found"

  IO.eprintln s!"Following dependency graph from {roots.size} project declarations..."
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut directSorry : Array Name := #[]
  let mut missing : Array Name := #[]
  let mut bodies := 0
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if seen.size % 10000 == 0 then
      IO.eprintln s!"  followed {seen.size} declarations; pending {todo.size}"
    let some ci := checked.find? n | do
      missing := missing.push n
      continue
    let tyDeps := ci.type.getUsedConstants
    let val := ci.value? (allowOpaque := true)
    let valDeps := val.map Expr.getUsedConstants |>.getD #[]
    if val.isSome then bodies := bodies + 1
    if tyDeps.contains ``sorryAx || valDeps.contains ``sorryAx then
      directSorry := directSorry.push n
    todo := todo ++ tyDeps ++ valDeps
    match ci with
    | .axiomInfo _ => axioms := axioms.insert n
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()

  let axiomList := axioms.toArray.qsort Name.lt
  let bad := axiomList.filter (!isAllowed ·)
  IO.println s!"Manifest modules: {modules.size}; modules owning declarations: {owningModules.size}"
  IO.println s!"Project declarations audited: {roots.size}; private names: {privateNames}"
  IO.println s!"Kinds: {theorems} theorems; {definitions} definitions; {opaques} opaque declarations; \
    {localAxioms.size} locally declared axioms; \
    {roots.size - theorems - definitions - opaques - localAxioms.size} other kernel declarations"
  for (group, count) in moduleCounts.toArray.qsort (fun x y => Name.lt x.1 y.1) do
    IO.println s!"  {group}: {count} project declarations"
  IO.println s!"Reachable declarations followed: {seen.size}; retained bodies inspected: {bodies}"
  IO.println s!"Transitive axiom union: {axiomList}"
  IO.println s!"Direct sorryAx occurrences (declaration names): {directSorry.qsort Name.lt}"
  IO.println s!"Locally declared axioms: {localAxioms.qsort Name.lt}"
  IO.println s!"Unresolved references: {missing.qsort Name.lt}"
  IO.println s!"Disallowed reachable axioms: {bad}"
  let pass := localAxioms.isEmpty && bad.isEmpty && directSorry.isEmpty && missing.isEmpty
  IO.println (if pass then "STRATUM PASS" else "STRATUM FAILED")
  if let some f := summary then
    let counts := [modules.size, owningModules.size, roots.size, privateNames, theorems,
      definitions, opaques, localAxioms.size]
    let fields := counts.map toString ++ [",".intercalate (axiomList.toList.map toString)]
    IO.FS.writeFile f ("\t".intercalate fields ++ "\n")
  return if pass then 0 else 1

def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  match args with
  | [manifest] => audit manifest none
  | [manifest, summary] => audit manifest (some summary)
  | _ => throw <| IO.userError "usage: lean --run WholeProjectAxiomAudit.lean MODULE_MANIFEST [SUMMARY]"
