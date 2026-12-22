module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignModule
import Mathlib.Tactic

/-! Removing zero atoms leaves every represented sign unchanged.
This compares the very same quotient unitaries before and after
replacing the ambient labels by the live marked subtype. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterMaskedSignSubgroup

open Matrix Filter Finset CenterSignRounding TracialCenterSignModule TracialUnitaryQuotient
open scoped BigOperators

variable {I : Type} (d : I → ℕ) {J : I → Type}
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (s : ∀ i, J i → Bool)
variable (P : ∀ i, Atoms (J i) (Fin (d i)))
variable (Q : ∀ i, Atoms {j : J i // s i j = true} (Fin (d i)))
variable (hMatch : ∀ i j, (Q i).p j = (P i).p j.val)
variable (hZero : ∀ i j, s i j = false → (P i).p j = 0)

include hMatch hZero in
theorem form_restrict (i : I) (f : J i → ℝ) :
    form (Q i) (fun j => f j.val) = form (P i) f := by
  unfold form
  simp only [hMatch]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun j => s i j = true))
    (by simp) (fun j => (f j : ℂ) • (P i).p j), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases hs : s i j
  · simp only [Bool.false_eq_true, ite_false, hZero i j hs, smul_zero]
  · simp only [ite_true]

include hMatch hZero in
theorem bitUnits_restrict (f : ∀ i, J i → ZMod 2) :
    bitUnits d Q (fun i j => f i j.val) = bitUnits d P f := by
  funext i
  apply Subtype.ext
  exact form_restrict d s P Q hMatch hZero i (fun j => phase (f i j))

include hMatch hZero in
theorem subgroup_eq (l : Filter I) : signSubgroup d l Q = signSubgroup d l P := by
  ext x
  constructor
  · rintro ⟨f, hf⟩
    let b (i : I) (j : J i) : ZMod 2 := if h : s i j = true then f.toAdd i ⟨j, h⟩ else 0
    have hb : (fun i (j : {j : J i // s i j = true}) => b i j.val) = f.toAdd := by
      funext i j
      simp only [b, dite_eq_left j.property]
    refine ⟨Multiplicative.ofAdd b, ?_⟩
    change q l d (bitUnits d P b) = x
    change q l d (bitUnits d Q f.toAdd) = x at hf
    rw [← bitUnits_restrict d s P Q hMatch hZero b, hb, hf]
  · rintro ⟨f, hf⟩
    refine ⟨Multiplicative.ofAdd (fun i (j : {j : J i // s i j = true}) => f.toAdd i j.val), ?_⟩
    change q l d (bitUnits d Q (fun i j => f.toAdd i j.val)) = x
    change q l d (bitUnits d P f.toAdd) = x at hf
    rw [bitUnits_restrict d s P Q hMatch hZero, hf]

end Papers.LowTotalDegree.BCSHalting.CenterMaskedSignSubgroup
