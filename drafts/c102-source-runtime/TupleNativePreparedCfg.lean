module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic

/-! Native binary certificates for finite-symbol machines from prepared work tapes.
Opening such a machine at an arbitrary prepared configuration needs no extra
physical loader: the work tapes themselves are serialized with the existing
finite-storage encoding, and each transition is decided by a finite table. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing Turing.MultiTapeTM Cslib.Turing

variable {k : ℕ} {Sym Q : Type}

abbrev NativePreparedState (k : ℕ) (Sym Q : Type) :=
  Option Q × ((Fin k → BiTape Sym) × List Sym)

noncomputable def nativePreparedEncoding [Finite Sym] [Finite Q] :
    NativePreparedState k Sym Q ↪ List Bool :=
  encPair (encFinite (Option Q))
    (encPair (encPi (encBiTape (encFinite Sym))) (encList (encFinite Sym)))

def nativePreparedAction (a : Action k Sym Q) (c : NativePreparedState k Sym Q) :
    NativePreparedState k Sym Q :=
  (a.state,(fun j => (c.2.1 j).step (a.workTapes j)),c.2.2 ++ a.output.toList)

def nativePreparedRead (c : NativePreparedState k Sym Q) : Option Q × (Fin k → Option Sym) :=
  (c.1,fun j => (c.2.1 j).head)

noncomputable def nativePreparedStep (M : MultiTapeTM k Sym Q) (c : NativePreparedState k Sym Q) :
    NativePreparedState k Sym Q :=
  (nativePreparedRead c).1.elim c (fun q => nativePreparedAction
    (M.tr q none (nativePreparedRead c).2) c)

private theorem nativePreparedAction_polytime [Finite Sym] [Finite Q] (a : Action k Sym Q) :
    ComputableInPolyTime (nativePreparedAction a) nativePreparedEncoding
      nativePreparedEncoding := by
  have hw : ComputableInPolyTime (fun c : NativePreparedState k Sym Q => c.2.1)
      nativePreparedEncoding (encPi (encBiTape (encFinite Sym))) := by
    unfold nativePreparedEncoding
    fun_prop
  have ho : ComputableInPolyTime (fun c : NativePreparedState k Sym Q => c.2.2)
      nativePreparedEncoding (encList (encFinite Sym)) := by
    unfold nativePreparedEncoding
    fun_prop
  have hstep := ComputableInPolyTime.pi fun j =>
    ComputableInPolyTime.biTape_step (a.workTapes j)
      ((ComputableInPolyTime.pi_apply _ j).comp hw)
  have hout := ComputableInPolyTime.listAppend' ho (ComputableInPolyTime.const a.output.toList)
  exact (ComputableInPolyTime.const a.state).prod (hstep.prod hout)

theorem nativePreparedStep_polytime [Finite Sym] [Finite Q] (M : MultiTapeTM k Sym Q) :
    ComputableInPolyTime (nativePreparedStep M) nativePreparedEncoding nativePreparedEncoding := by
  have hq : ComputableInPolyTime (fun c : NativePreparedState k Sym Q => c.1)
      nativePreparedEncoding (encFinite (Option Q)) := by
    unfold nativePreparedEncoding
    fun_prop
  have hw : ComputableInPolyTime (fun c : NativePreparedState k Sym Q => c.2.1)
      nativePreparedEncoding (encPi (encBiTape (encFinite Sym))) := by
    unfold nativePreparedEncoding
    fun_prop
  have hs := ComputableInPolyTime.pi fun j =>
    (ComputableInPolyTime.biTape_head _).comp ((ComputableInPolyTime.pi_apply _ j).comp hw)
  have hread : ComputableInPolyTime nativePreparedRead nativePreparedEncoding
      (encPair (encFinite (Option Q)) (encPi (encOption (encFinite Sym)))) := hq.prod hs
  exact hread.finite_cases (branch := fun (tag : Option Q × (Fin k → Option Sym)) c =>
    tag.1.elim c (fun q => nativePreparedAction (M.tr q none tag.2) c))
    (fun ⟨q, heads⟩ => by
      cases q with
      | none => exact ComputableInPolyTime.id'
      | some q => exact nativePreparedAction_polytime (M.tr q none heads))

def nativePreparedToFinite (c : NativePreparedState k Sym Q) : FiniteCfg k Sym Q :=
  ⟨[],c.1,1,c.2.1,c.2.2⟩

def NativePreparedRepresents (c : NativePreparedState k Sym Q)
    (cfg : Turing.Cfg k Sym Q []) : Prop :=
  (nativePreparedToFinite c).Represents cfg

theorem nativePreparedStep_represents (M : MultiTapeTM k Sym Q)
    (hzero : ∀ q heads, (M.tr q none heads).inputTape = .zero)
    {c : NativePreparedState k Sym Q} {cfg : Turing.Cfg k Sym Q []}
    (h : NativePreparedRepresents c cfg) :
    NativePreparedRepresents (nativePreparedStep M c) (M.step cfg) := by
  have hs : c.1 = cfg.state := h.state
  have hr : (nativePreparedRead c).2 = cfg.workTapeSymbols := h.workTapeSymbols
  have hblank : cfg.inputSymbol = none := by
    have hp : cfg.inputPos = (1 : Fin 2) := h.inputPos.symm
    exact inputSymbol_eq_none_of_boundary (Or.inr (congrArg Fin.val hp))
  cases hc : c.1 with
  | none =>
      rw [MultiTapeTM.step_of_halt (hs ▸ hc)]
      change NativePreparedRepresents _ cfg
      unfold nativePreparedStep nativePreparedRead
      rw [hc, Option.elim_none]
      exact h
  | some q =>
      rw [MultiTapeTM.step_of_state (hs ▸ hc), hblank, ← hr]
      change NativePreparedRepresents
        (c.1.elim c (fun q' => nativePreparedAction (M.tr q' none (nativePreparedRead c).2) c)) _
      rw [hc, Option.elim_some]
      let a := M.tr q none (nativePreparedRead c).2
      have ha := h.step a
      refine ⟨ha.state, ?_, ha.workTapes, ha.output⟩
      have hz : a.inputTape = .zero := hzero q (nativePreparedRead c).2
      have hap : (nativePreparedToFinite c).inputPos = (a.apply cfg).inputPos := by
        have hp := ha.inputPos
        change moveInputPos (nativePreparedToFinite c).inputPos a.inputTape = _ at hp
        rw [hz] at hp
        exact (Turing.moveInputPos_zero _).symm.trans hp
      exact hap

theorem nativePreparedRun_represents (M : MultiTapeTM k Sym Q)
    (hzero : ∀ q heads, (M.tr q none heads).inputTape = .zero)
    {c : NativePreparedState k Sym Q} {cfg : Turing.Cfg k Sym Q []}
    (h : NativePreparedRepresents c cfg) (t : ℕ) :
    NativePreparedRepresents ((nativePreparedStep M)^[t] c) (M.runFrom cfg t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
      rw [Function.iterate_succ_apply', MultiTapeTM.runFrom, Function.iterate_succ_apply']
      exact nativePreparedStep_represents M hzero ih

end Papers.LowTotalDegree.Tuple
