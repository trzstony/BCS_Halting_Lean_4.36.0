module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawLayout
public import Papers.LowTotalDegree.ProjectionPCPNativeTicketTable
import Mathlib.Tactic

/-! Uniformly expand the actual private field draws into short tickets.
Each row routine sees the fixed prepared input and its own draw only. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPNativeEmitterCompose

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity
open ProjectionPCPFieldBitNativeDrawSupport ProjectionPCPFieldBitNativeDrawLayout
open ProjectionPCPNativeTicketTable

variable {Input Context : Type} (prep : Input → Context)
  (privateDraws : Input → List DrawWire) (one : Context × DrawWire → Tickets)

def emit (i : Input) : Tickets := (privateDraws i).flatMap fun a => one (prep i, a)

theorem emit_polytime (inEnc : Input ↪ List Bool) (ctxEnc : Context ↪ List Bool)
    (hp : ComputableInPolyTime prep inEnc ctxEnc)
    (hd : ComputableInPolyTime privateDraws inEnc (encList drawWireEncoding))
    (ho : ComputableInPolyTime one (encPair ctxEnc drawWireEncoding) ticketsEncoding) :
    ComputableInPolyTime (emit prep privateDraws one) inEnc ticketsEncoding := by
  apply ComputableInPolyTime.flatMapWithInput hd
  exact ho.comp ((hp.comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _))

def emitFormula {Γ : Type} (prep : CNF ℕ → Γ) (one : Γ × DrawWire → Tickets) :
    CNF ℕ → Tickets := emit prep formulaDraws one

theorem emitFormula_polytime {Γ : Type} (a : Γ ↪ List Bool)
    (prep : CNF ℕ → Γ) (one : Γ × DrawWire → Tickets)
    (hp : ComputableInPolyTime prep encCNF a)
    (ho : ComputableInPolyTime one (encPair a drawWireEncoding) ticketsEncoding) :
    ComputableInPolyTime (emitFormula prep one) encCNF ticketsEncoding :=
  emit_polytime prep formulaDraws one encCNF a hp formulaDraws_polytime ho

theorem emit_perm_of_draw_perm (i : Input) (draws : List DrawWire)
    (h : (privateDraws i).Perm draws) :
    (emit prep privateDraws one i).Perm (draws.flatMap fun a => one (prep i, a)) := by
  exact h.flatMap_right _

end Papers.LowTotalDegree.ProjectionPCPNativeEmitterCompose
