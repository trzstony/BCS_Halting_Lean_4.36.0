import Lean
import Lean.Util.FoldConsts

/-! Audit actual kernel proof and type dependencies, including opaque theorem
bodies when exported in the environment. Not a proof-producing tactic. -/
namespace HaltingLCS.ProofRouteAudit
open Lean Elab Command

structure Inventory where
  visited : NameSet := {}
  unresolved : NameSet := {}

partial def walk (env : Environment) (todo : List Name) (s : Inventory) : Inventory :=
  match todo with
  | [] => s
  | n :: rest =>
    if s.visited.contains n then walk env rest s
    else
      let t := { s with visited := s.visited.insert n }
      match env.checked.get.find? n with
      | some info =>
        walk env (info.getUsedConstantsAsSet.toArray.toList ++ rest) t
      | none =>
        walk env rest { t with unresolved := t.unresolved.insert n }

def inventory (env : Environment) (root : Name) : Inventory :=
  walk env [root] {}

def audit (root : Name) (required forbidden : List Name) : CommandElabM Unit := do
  let env ← getEnv
  unless (env.find? root).isSome do throwError "Unknown audit root {root}"
  let inv := inventory env root
  logInfo m!"Proof route {root}: {inv.visited.toArray.size} reachable kernel constants; {inv.unresolved.toArray.size} unresolved references."
  for n in required do
    unless inv.visited.contains n do
      throwError "Required proof-route dependency absent from {root}: {n}"
    logInfo m!"REQUIRED_DEPENDENCY {n}"
  for n in forbidden do
    if inv.visited.contains n then throwError "Forbidden shortcut reached by {root}: {n}"
    logInfo m!"FORBIDDEN_DEPENDENCY_ABSENT {n}"
  if !inv.unresolved.isEmpty then
    logWarning m!"Unresolved references: {inv.unresolved.toArray}"
  logInfo m!"PROOF_ROUTE_AUDIT_PASS {root}"

end HaltingLCS.ProofRouteAudit
