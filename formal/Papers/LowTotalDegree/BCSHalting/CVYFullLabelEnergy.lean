module

public import Papers.LowTotalDegree.BCSHalting.CVYFullNormalLocalEnergy
import Mathlib.Tactic

/-! Multiplicity weighting converts the CVY local walk energy to its two
actual generator/relator defect averages. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullLabelEnergy

open Finset Matrix CVYFullLocalEnergy CVYFullNormalLocalEnergy
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n I T S R : Type} [Fintype n] [DecidableEq n] [Fintype I] [Fintype T]
variable [Fintype S] [Fintype R]
local notation "M" => Matrix n n ℂ

def countWeight [DecidableEq T] (label : I → T) (t : T) : ℝ :=
  ∑ i, if label i = t then 1 else 0

theorem countWeight_identity [DecidableEq T] (label : I → T) (c : T → ℝ) :
    (∑ t, countWeight label t * c t) = ∑ i, c (label i) := by
  simp only [countWeight, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem weighted_domination [DecidableEq T] (label : I → T) (w c : T → ℝ) (K : ℝ)
    (hc : ∀ t, 0 ≤ c t) (hDom : ∀ t, w t ≤ K * countWeight label t) :
    (∑ t, w t * c t) ≤ K * ∑ i, c (label i) := by
  calc
    _ ≤ ∑ t, (K * countWeight label t) * c t :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hDom t) (hc t)
    _ = _ := by simp only [mul_assoc, ← Finset.mul_sum, countWeight_identity]

def labelOperator (U : S → unitary M) (V : R → unitary M) (t : S ⊕ R) : M :=
  t.elim (fun s => (U s : M)) (fun r => relatorHalf (V r))

omit [Fintype S] [Fintype R] in
theorem labelOperator_contracts (U : S → unitary M) (V : R → unitary M) (t : S ⊕ R) :
    (1 - (labelOperator U V t)ᴴ * labelOperator U V t).PosSemidef ∧
      (1 - labelOperator U V t * (labelOperator U V t)ᴴ).PosSemidef := by
  cases t with
  | inl s =>
    have h₁ : (U s : M)ᴴ * (U s : M) = 1 := Unitary.star_mul_self_of_mem (U s).property
    have h₂ : (U s : M) * (U s : M)ᴴ = 1 := Unitary.mul_star_self_of_mem (U s).property
    simp only [labelOperator, Sum.elim_inl, h₁, h₂, sub_self]
    exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  | inr r => exact relatorHalf_contracts (V r)

theorem label_energy_bound [DecidableEq S] [DecidableEq R] (label : I → S ⊕ R)
    (μ : S → ℝ) (ν : R → ℝ) (U : S → unitary M) (V : R → unitary M)
    (A : M) (hA : A.IsHermitian)
    (hDom : ∀ t, t.elim μ ν ≤ (4 / (Fintype.card I : ℝ)) * countWeight label t) :
    (∑ s, μ s * ‖A * (U s : M) - (U s : M) * A‖ ^ 2) +
        (∑ r, ν r * ‖((V r : M) - 1) * A‖ ^ 2) ≤
      (16 / (Fintype.card I : ℝ)) * ∑ i, localEnergy (labelOperator U V (label i)) A := by
  let c (t : S ⊕ R) := t.elim
    (fun s => ‖A * (U s : M) - (U s : M) * A‖ ^ 2)
    (fun r => ‖((V r : M) - 1) * A‖ ^ 2)
  have hc (t : S ⊕ R) : 0 ≤ c t := by cases t <;> exact sq_nonneg _
  have hT (t : S ⊕ R) : c t ≤ 4 * localEnergy (labelOperator U V t) A := by
    cases t with
    | inl s =>
      simp only [c, Sum.elim_inl, labelOperator, unitary_local_energy A hA]
      linarith only [sq_nonneg ‖A * (U s : M) - (U s : M) * A‖]
    | inr r =>
      simp only [c, Sum.elim_inr, labelOperator, relator_local_energy A hA]
      linarith only [sq_nonneg ‖A * relatorHalf (V r) - relatorHalf (V r) * A‖]
  have hWeighted := weighted_domination label (fun t => t.elim μ ν) c _ hc hDom
  rw [Fintype.sum_sum_type] at hWeighted
  simp only [c, Sum.elim_inl, Sum.elim_inr] at hWeighted
  refine hWeighted.trans ?_
  have hh : (∑ i, c (label i)) ≤ 4 * ∑ i, localEnergy (labelOperator U V (label i)) A := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hT (label i)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

end Papers.LowTotalDegree.BCSHalting.CVYFullLabelEnergy
