module

public import Papers.LowTotalDegree.TuplePredictionMass
import Mathlib.Tactic

/-! Charge any outside-variable component to the sum of the five prediction
checks. The five measurements use different visible coordinate blocks but the
same global polynomial outcome and the same state. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum DiagonalSampling MvPolynomial
open scoped ComplexOrder Kronecker

variable {F G ι κ : Type} [Field F] [Fintype F] [Fintype G]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

open scoped Classical in
/-- Finite union bound for the mass of polynomial outcomes. -/
theorem mass_five_union (bad : Fin 5 → Finset G) (w : G → ℝ) (hw : ∀ g, 0 ≤ w g) :
    ∑ g ∈ univ.filter (fun g => ∃ i, g ∈ bad i), w g ≤ ∑ i, ∑ g ∈ bad i, w g := by
  classical
  simp only [sum_filter]
  simp_rw [show ∀ i, ∑ g ∈ bad i, w g = ∑ g, if g ∈ bad i then w g else 0 from fun i => by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]]
  rw [Finset.sum_comm]
  refine sum_le_sum fun g _ => ?_
  by_cases h : ∃ i, g ∈ bad i
  · obtain ⟨i, hi⟩ := h
    rw [ite_eq_left ⟨i, hi⟩]
    have hs := single_le_sum (s := (univ : Finset (Fin 5)))
      (f := fun i => if g ∈ bad i then w g else 0) (fun j _ => by split_ifs <;> simp [hw])
      (mem_univ i)
    simpa only [hi, ite_true] using hs
  · have hn (i : Fin 5) : g ∉ bad i := fun hi => h ⟨i, hi⟩
    simp [hn]

open scoped Classical in
/-- The bad mass of any of the five components, multiplied by the common root
gap, is bounded by the sum of the five actual quantum prediction losses.
For each component `i`, the polynomial is represented in its own split of the
same visible and hidden coordinate blocks. -/
theorem quantum_five_outside_mass (ρ : Density) (hρ : ρ.PosSemidef)
    (m n : Fin 5 → ℕ) (p : (i : Fin 5) → G → MvPolynomial (Fin (n i) ⊕ Fin (m i)) F)
    (d : ℕ) (hd : d ≤ Fintype.card F) (degree : ∀ i g, (p i g).totalDegree ≤ d)
    (M : (i : Fin 5) → (Fin (m i) → F) → POVM F ι) (Q : POVM G κ)
    (bad : Fin 5 → Finset G)
    (hbad : ∀ i g, g ∈ bad i → 0 < (sumAlgEquiv F (Fin (n i)) (Fin (m i)) (p i g)).totalDegree) :
    (1 - (d : ℝ) / Fintype.card F) *
      (∑ g ∈ univ.filter (fun g => ∃ i, g ∈ bad i), (((1 ⊗ₖ Q.effect g) * ρ).trace).re) ≤
        ∑ i, avg univ (fun y : Fin (m i) → F => avg univ (fun z : Fin (n i) → F =>
          MixedBlock.prob ρ (M i y) Q (fun b g => eval (Sum.elim z y) (p i g) ≠ b))) := by
  let w : G → ℝ := fun g => (((1 ⊗ₖ Q.effect g) * ρ).trace).re
  have hw (g : G) : 0 ≤ w g :=
    Comparison.re_trace_mul_nonneg (Matrix.PosSemidef.one.kronecker (Q.posSemidef g)) hρ
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ : 0 ≤ 1 - (d : ℝ) / Fintype.card F :=
    sub_nonneg.mpr ((div_le_one hq).mpr (Nat.cast_le.mpr hd))
  calc
    _ ≤ (1 - (d : ℝ) / Fintype.card F) * ∑ i, ∑ g ∈ bad i, w g :=
      mul_le_mul_of_nonneg_left (mass_five_union bad w hw) hΔ
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => quantum_prediction_mass ρ hρ (M i) Q (p i)
        (degree i) (bad i) (fun g hg => hbad i g hg)

end Papers.LowTotalDegree.Tuple
