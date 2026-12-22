module

public import Papers.LowTotalDegree.ProjectionPCPShortVerifier
public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! For arbitrary biased fixed occurrences, the two random slots of a
repair triple both have at most twice the uniform nonzero mass. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortOccurrence

open Finset Cslib.Quantum ProjectionPCPShortTables
open BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryPuncturedFourier
open BCSHalting.RecoveryDistance
open scoped BigOperators ComplexOrder

variable {J : Type}

abbrev Partner (r : Point J Bit) := {t : Point J Bit // t ≠ r}

def chosenPair (r : Point J Bit) (t : Partner r) : OrderedPair J Bit :=
  ⟨(r, t.val), Ne.symm t.property⟩

def shift (r : Point J Bit) (t : Partner r) : Partner r :=
  ⟨sumPoint r t.val t.property.symm, by
    intro h
    have hv := congrArg Subtype.val h
    change r.val + t.val.val = r.val at hv
    exact t.val.property (add_left_cancel (hv.trans (add_zero _).symm))⟩

theorem shift_involutive (r : Point J Bit) : Function.Involutive (shift r) := by
  intro t
  apply Subtype.ext
  apply Subtype.ext
  change r.val + (r.val + t.val.val) = t.val.val
  rw [← add_assoc, mask_add_self, zero_add]

def shiftEquiv (r : Point J Bit) : Partner r ≃ Partner r :=
  (shift_involutive r).toPerm

variable [Fintype J] [DecidableEq J]

theorem shift_average (r : Point J Bit) (f : Point J Bit → ℝ) :
    (𝔼 t : Partner r, f (shift r t).val) = 𝔼 t : Partner r, f t.val := by
  apply Fintype.expect_equiv (shiftEquiv r)
  intro t
  rfl

theorem partner_average_le (r : Point J Bit) (hcard : 2 ≤ Fintype.card (Point J Bit))
    (f : Point J Bit → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (𝔼 t : Partner r, f t.val) ≤ 2 * (𝔼 t : Point J Bit, f t) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  let S : Finset (Point J Bit) := univ.erase r
  have hs (t : Point J Bit) : t ∈ S ↔ t ≠ r := by simp [S]
  have hsum : (∑ t : Partner r, f t.val) = ∑ t ∈ S, f t :=
    (sum_subtype S hs _).symm
  have hsize : Fintype.card (Partner r) = Fintype.card (Point J Bit) - 1 := by
    rw [Fintype.card_of_subtype S hs]
    change (univ.erase r).card = _
    rw [card_erase_of_mem (mem_univ _), card_univ]
  have hle : (∑ t ∈ S, f t) ≤ ∑ t : Point J Bit, f t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)
  have hn : (1 : ℝ) ≤ Fintype.card (Partner r) := by exact_mod_cast (by omega : 1 ≤ _)
  have hn' : (0 : ℝ) < Fintype.card (Point J Bit) := by exact_mod_cast (by omega : 0 < _)
  have hr : (Fintype.card (Point J Bit) : ℝ) ≤ 2 * Fintype.card (Partner r) := by
    exact_mod_cast (by omega : Fintype.card (Point J Bit) ≤ 2 * Fintype.card (Partner r))
  rw [hsum]
  have hp : (0 : ℝ) < Fintype.card (Partner r) := by linarith
  refine (div_le_div_of_nonneg_right hle hp.le).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hp hn']
  calc
    _ ≤ (∑ i, f i) * (2 * Fintype.card (Partner r)) :=
      mul_le_mul_of_nonneg_left hr (sum_nonneg fun x _ => hf x)
    _ = _ := by ring

theorem shifted_partner_average_le (r : Point J Bit) (hcard : 2 ≤ Fintype.card (Point J Bit))
    (f : Point J Bit → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (𝔼 t : Partner r, f (shift r t).val) ≤ 2 * (𝔼 t : Point J Bit, f t) :=
  (shift_average r f).le.trans (partner_average_le r hcard f hf)

variable {ι κ A : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype A]

/-- Repair on the two random slots transfers to the target slot within one
joint experiment by the two exact parity identities. -/
theorem repair_target {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (T : POVM (Fin 4) ι) (D : POVM A κ) (digit : A → Fin 3 → Bit)
    (hEven : ∀ a, digit a 2 = digit a 0 + digit a 1) :
    MixedBlock.prob ρ T D (fun t a => evenTriple t 0 ≠ digit a 0) ≤
      MixedBlock.prob ρ T D (fun t a => evenTriple t 1 ≠ digit a 1) +
        MixedBlock.prob ρ T D (fun t a => evenTriple t 2 ≠ digit a 2) := by
  apply prob_union_le hρ
  intro t a h
  by_contra! h'
  apply h
  apply add_right_cancel (b := digit a 1)
  rw [← h'.1, ← evenTriple_legal, h'.2, hEven, h'.1]

end Papers.LowTotalDegree.ProjectionPCPShortOccurrence
