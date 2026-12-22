module

public import Papers.LowTotalDegree.BCSHalting.RationalVerifierCode
import Mathlib.Tactic

/-! The uniform-incidence three-variable verifier has classical value at least five sixths. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.RationalVerifierCode

open ThreeVariableVerifierCore QuantumParallelRepetition SampledComparisonGame Finset

variable {J V : Type} [Fintype J]

def assigned (f : V → Bool) (e : Equation V) : Answer :=
  (f (e.1 0), f (e.1 1), f (e.1 2))

def repaired (f : V → Bool) (e : Equation V) : Answer :=
  (decodeThreeAnswer e.2 (f (e.1 0), f (e.1 1))).val

private theorem repair_truth (a b c rhs : Bool) :
    let r := (decodeThreeAnswer rhs (a,b)).val
    (if responseAtSlot r 0 = a then (1 : ℝ) else 0) +
      (if responseAtSlot r 1 = b then 1 else 0) +
      (if responseAtSlot r 2 = c then 1 else 0) =
      2 + if parity3 (a,b,c) = rhs then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases rhs <;>
    norm_num [decodeThreeAnswer, parity3, responseAtSlot]

theorem repaired_accept (f : V → Bool) (e : Equation V) (he : Function.Injective e.1) :
    (∑ i : Fin 3, if accept e (e.1 i) (repaired f e) (f (e.1 i)) = true then (1 : ℝ) else 0) =
      2 + if parity3 (assigned f e) = e.2 then 1 else 0 := by
  simp only [accept_slot_eq e he, (decodeThreeAnswer e.2 (f (e.1 0), f (e.1 1))).property,
    repaired, assigned, true_and, decide_eq_true_eq, Fin.sum_univ_three]
  exact repair_truth (f (e.1 0)) (f (e.1 1)) (f (e.1 2)) e.2

section Flip

variable [DecidableEq V]

def flip (v : V) (f : V → Bool) : V → Bool := Function.update f v (!f v)

theorem flip_involution (v : V) : Function.Involutive (flip v) := by
  intro f
  funext w
  by_cases h : w = v
  · subst w; simp [flip]
  · simp [flip, Function.update_of_ne h]

def flipEquiv (v : V) : (V → Bool) ≃ (V → Bool) := (flip_involution v).toPerm

theorem assigned_flip (f : V → Bool) (e : Equation V) (he : Function.Injective e.1) :
    parity3 (assigned (flip (e.1 2) f) e) = !(parity3 (assigned f e)) := by
  have h₀ : e.1 0 ≠ e.1 2 := he.ne (by decide)
  have h₁ : e.1 1 ≠ e.1 2 := he.ne (by decide)
  simp only [assigned, flip, Function.update_of_ne h₀, Function.update_of_ne h₁,
    Function.update_self, parity3]
  cases f (e.1 0) <;> cases f (e.1 1) <;> cases f (e.1 2) <;> rfl

end Flip

variable [Fintype V]

section Scores

variable [DecidableEq V]

theorem parity_success_sum (e : Equation V) (he : Function.Injective e.1) :
    (∑ f : V → Bool, if parity3 (assigned f e) = e.2 then (1 : ℝ) else 0) =
      Fintype.card (V → Bool) / 2 := by
  classical
  let g (f : V → Bool) : ℝ := if parity3 (assigned f e) = e.2 then 1 else 0
  have hflip (f : V → Bool) : g f + g (flipEquiv (e.1 2) f) = 1 := by
    change g f + g (flip (e.1 2) f) = 1
    unfold g
    rw [assigned_flip f e he]
    cases parity3 (assigned f e) <;> cases e.2 <;> norm_num
  have hswap : (∑ f, g (flipEquiv (e.1 2) f)) = ∑ f, g f :=
    Fintype.sum_equiv (flipEquiv (e.1 2)) _ _ fun _ => rfl
  have h : (∑ f : V → Bool, (g f + g (flipEquiv (e.1 2) f))) = ∑ _ : V → Bool, (1 : ℝ) :=
    Finset.sum_congr rfl fun f _ => hflip f
  simp only [sum_add_distrib, hswap, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  change (∑ f, g f) = _
  linarith

/-- Acceptance of the repaired deterministic strategy in the original visible question law. -/
def repairScore (C : Code J V) (f : V → Bool) : ℝ :=
  let G := ThreeVariableVerifierCore.game (sampler C)
  ∑ e, ∑ v, G.questionWeight e v * if G.predicate e v (repaired f e) (f v) = true then 1 else 0

omit [DecidableEq V] in
theorem repairScore_eq (C : Code J V) (f : V → Bool) :
    repairScore C f =
      ∑ j, (C.mass j : ℝ) / 3 * (2 + if parity3 (assigned f (C.row j)) = (C.row j).2
        then 1 else 0) := by
  classical
  unfold repairScore
  change (∑ e, ∑ v, pushedWeight (sampler C).mass (sampler C).row
      (fun a => ((sampler C).row a).1 ((sampler C).slot a)) e v *
      if accept e v (repaired f e) (f v) = true then 1 else 0) = _
  rw [sum_pushedWeight, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sampler, slotMass, Rat.cast_div, Rat.cast_ofNat, ← mul_sum]
  rw [repaired_accept f (C.row j) (C.distinct j)]

theorem repairScore_sum (C : Code J V) :
    (∑ f : V → Bool, repairScore C f) = (Fintype.card (V → Bool) : ℝ) * (5 / 6) := by
  simp only [repairScore_eq]
  rw [Finset.sum_comm]
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hz (j : J) :
      (∑ f : V → Bool, if parity3 (assigned f (C.row j)) = (C.row j).2 then (1 : ℝ) else 0) =
        Fintype.card (V → Bool) / 2 := parity_success_sum (C.row j) (C.distinct j)
  simp only [hz]
  have hC : (∑ j, (C.mass j : ℝ)) = 1 := by exact_mod_cast C.normalized
  calc
    _ = ∑ j, (C.mass j : ℝ) * ((Fintype.card (V → Bool) : ℝ) * (5 / 6)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [← Finset.sum_mul, hC, one_mul]

omit [DecidableEq V] in
/-- Some legal deterministic row repair achieves at least five sixths, for arbitrary rational
row weights and a uniform independent slot. -/
theorem exists_repairScore_ge_five_sixths (C : Code J V) :
    ∃ f : V → Bool, (5 / 6 : ℝ) ≤ repairScore C f := by
  classical
  by_contra! h
  have hn : (univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, mem_univ _⟩
  have hs := sum_lt_sum_of_nonempty hn (fun f _ => h f)
  rw [repairScore_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  exact (lt_irrefl _ hs)

end Scores

end Papers.LowTotalDegree.BCSHalting.RationalVerifierCode
