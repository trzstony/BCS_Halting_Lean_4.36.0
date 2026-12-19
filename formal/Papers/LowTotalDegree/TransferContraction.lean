module

public import Papers.LowTotalDegree.CutCheck
public import Papers.LowTotalDegree.TransferPowers
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! The compressed check channel is a positive contraction as an operator on vectorized matrices. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder Kronecker

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {n I : Type*} [Fintype n] [DecidableEq n] [Fintype I]

local notation "CM" => Matrix (n × n) (n × n) ℂ

omit [Fintype n] [DecidableEq n] in
lemma sandwichMatrix_eq_kron (X : Matrix n n ℂ) :
    sandwichMatrix X = X ⊗ₖ Xᵀ := rfl

/-- Matrix of the transfer channel on Hilbert–Schmidt operator space, not its Choi matrix. -/
noncomputable def transferMatrix (w : I → ℝ) (Z : I → Matrix n n ℂ) : CM :=
  ∑ j, (w j : ℂ) • sandwichMatrix (Z j)

omit [DecidableEq n] in
lemma transferMatrix_psd {w : I → ℝ} (hw : ∀ j, 0 ≤ w j) {Z : I → Matrix n n ℂ}
    (hZ : ∀ j, (Z j).PosSemidef) : (transferMatrix w Z).PosSemidef := by
  refine posSemidef_sum _ fun j _ => ?_
  rw [← rsmul, sandwichMatrix_eq_kron]
  exact ((hZ j).kronecker (hZ j).transpose).smul (hw j)

/-- For positive effects adding to the identity after averaging, the averaged conjugations
are dominated by the Hilbert–Schmidt identity. -/
lemma transferMatrix_sub_one_psd {w : I → ℝ} (hw : ∀ j, 0 ≤ w j) {Z : I → Matrix n n ℂ}
    (hZ : ∀ j, (Z j).PosSemidef) (hZ1 : ∀ j, (1 - Z j).PosSemidef)
    (hSum : ∑ j, (w j : ℂ) • Z j = 1) :
    (1 - transferMatrix w Z).PosSemidef := by
  have hSumKron : (∑ j, (w j : ℂ) • (Z j ⊗ₖ (1 : Matrix n n ℂ))) = 1 := by
    calc
      _ = (∑ j, (w j : ℂ) • Z j) ⊗ₖ (1 : Matrix n n ℂ) := by
        ext a b
        change (∑ j, (w j : ℂ) • (Z j ⊗ₖ (1 : Matrix n n ℂ))) a b =
          (∑ j, (w j : ℂ) • Z j) a.1 b.1 * (1 : Matrix n n ℂ) a.2 b.2
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
        rfl
      _ = _ := by rw [hSum, one_kronecker_one]
  have he :
      1 - transferMatrix w Z = ∑ j, (w j : ℂ) • (Z j ⊗ₖ (1 - Z j)ᵀ) := by
    rw [← hSumKron, transferMatrix, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ext a b
    change (w j : ℂ) * (Z j a.1 b.1 * (1 : Matrix n n ℂ) a.2 b.2) -
      (w j : ℂ) * (Z j a.1 b.1 * Z j b.2 a.2) =
      (w j : ℂ) * (Z j a.1 b.1 * ((1 : Matrix n n ℂ) - Z j) b.2 a.2)
    simp only [Matrix.sub_apply, Matrix.one_apply, eq_comm (a := a.2)]
    ring
  rw [he]
  refine posSemidef_sum _ fun j _ => ?_
  rw [← rsmul]
  exact ((hZ j).kronecker (hZ1 j).transpose).smul (hw j)

lemma transferMatrix_vec [Nonempty n] {w : I → ℝ} {Z : I → Matrix n n ℂ}
    (hZ : ∀ j, (Z j).IsHermitian) (X : Matrix n n ℂ) :
    transferMatrix w Z *ᵥ hvec X = hvec (ofChoi (averageCheckMap w Z) X) := by
  rw [ofChoi_averageCheckMap w hZ]
  ext a
  simp only [transferMatrix, sum_mulVec, smul_mulVec, sandwichMatrix_hvec, hvec, Finset.sum_apply,
    Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]

/-- Matrix multiplication by the transfer-matrix power is channel composition on operators. -/
lemma transferMatrix_pow_vec [Nonempty n] {w : I → ℝ} {Z : I → Matrix n n ℂ}
    (hZ : ∀ j, (Z j).IsHermitian) (r : ℕ) (X : Matrix n n ℂ) :
    (transferMatrix w Z) ^ r *ᵥ hvec X = hvec (ofChoi (compPow (averageCheckMap w Z) r) X) := by
  induction r with
  | zero => rw [pow_zero, Matrix.one_mulVec, ofChoi_compPow]; rfl
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, transferMatrix_vec hZ,
      compPow, ofChoi_comp, LinearMap.comp_apply]

/-- The actual compressed projections yield a positive contraction on operator space. -/
theorem Setup.cutTransfer_contraction {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    (S : Setup d ι) (V : Matrix d n ℂ) (hV : Vᴴ * V = 1) :
    let M := transferMatrix (fun i : ι × Bool => S.ν i.1) (S.cutProjection V)
    M.PosSemidef ∧ (1 - M).PosSemidef := by
  let w : ι × Bool → ℝ := fun j => S.ν j.1
  let Z : ι × Bool → Matrix n n ℂ := S.cutProjection V
  have hw (j : ι × Bool) : 0 ≤ w j := S.ν_nonneg j.1
  have hZ (j : ι × Bool) : (Z j).PosSemidef := S.cutProjection_psd V j
  have hZ1 (j : ι × Bool) : (1 - Z j).PosSemidef := S.cutProjection_compl V hV j
  have hSum : ∑ j, (w j : ℂ) • Z j = 1 := S.sum_cutProjection V hV
  exact ⟨transferMatrix_psd hw hZ, transferMatrix_sub_one_psd hw hZ hZ1 hSum⟩

end Papers.LowTotalDegree.Joint
