module

public import Papers.LowTotalDegree.BCSHalting.EnsembleStationarity
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Support projectors and the summed overlap estimate (e3). -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [DecidableEq N] in
theorem exists_abstention_support {Z : Matrix N N ℂ} (hZ : Z.PosSemidef) :
    ∃ P : Matrix N N ℂ, P.IsHermitian ∧ P * P = P ∧ P * Z = Z ∧ Z * P = Z ∧
      (∀ v : N → ℂ, Z *ᵥ v = 0 → P *ᵥ v = 0) := by
  classical
  obtain ⟨J, T, hJ, hT, hZrep⟩ := positive_support_decomposition hZ
  let P := J * Jᴴ
  have hP : P.IsHermitian := by
    change (J * Jᴴ)ᴴ = J * Jᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP2 : P * P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hPZ : P * Z = Z := by
    rw [hZrep]
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hZP : Z * P = Z := by
    have h := congrArg Matrix.conjTranspose hPZ
    simpa only [Matrix.conjTranspose_mul, hZ.isHermitian.eq, hP.eq] using h
  refine ⟨P, hP, hP2, hPZ, hZP, fun v hv => ?_⟩
  have hleft : Jᴴ * Z = T * Jᴴ := by
    calc
      _ = Jᴴ * (J * T * Jᴴ) := congrArg (fun M : Matrix N N ℂ => Jᴴ * M) hZrep
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have htv : T *ᵥ (Jᴴ *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hleft, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hdet := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
  have hjv : Jᴴ *ᵥ v = 0 := by
    have h := congrArg (fun u => T⁻¹ *ᵥ u) htv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
  change (J * Jᴴ) *ᵥ v = 0
  rw [← Matrix.mulVec_mulVec, hjv, Matrix.mulVec_zero]

omit [DecidableEq N] in
theorem columnNormSq_multiply (E : Matrix N N ℂ) (w : N → ℂ) :
    (star (E *ᵥ w) ⬝ᵥ (E *ᵥ w)).re = realForm (Eᴴ * E) w w := by
  simp only [realForm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

omit [DecidableEq N] in
theorem realForm_le_of_psd_sub {E F : Matrix N N ℂ}
    (h : (F - E).PosSemidef) (w : N → ℂ) :
    realForm E w w ≤ realForm F w w := by
  have h' := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg w)).1
  simpa only [realForm, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using h'

omit [DecidableEq N] in
theorem columnNormSq_real_smul (η : ℝ) (w : N → ℂ) :
    (star ((η : ℂ) • w) ⬝ᵥ ((η : ℂ) • w)).re = η ^ 2 * (star w ⬝ᵥ w).re := by
  simp only [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, pow_two]

omit [DecidableEq N] in
theorem projected_column_overlap (P C : Matrix N N ℂ) (hP : P.IsHermitian)
    (hP2 : P * P = P) (hC : C.IsHermitian) (hC2 : (C - C * C).PosSemidef)
    (η : ℝ) (w : N → ℂ) (hstat : P *ᵥ (C *ᵥ w) = (η : ℂ) • (P *ᵥ w)) :
    η ^ 2 * (star (P *ᵥ w) ⬝ᵥ (P *ᵥ w)).re ≤ realForm C w w := by
  classical
  have hcP : (1 - P).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2, sub_self, sub_zero] at h
    exact h
  have h₁ := realForm_le_of_psd_sub hcP (C *ᵥ w)
  have h₂ := realForm_le_of_psd_sub hC2 w
  have hc := columnNormSq_multiply C w
  rw [hC.eq] at hc
  rw [← hc] at h₂
  have hp := columnNormSq_multiply P (C *ᵥ w)
  rw [hP.eq, hP2] at hp
  rw [← hp, hstat, columnNormSq_real_smul] at h₁
  simp only [realForm, Matrix.one_mulVec] at h₁
  exact h₁.trans h₂

omit [DecidableEq N] in
theorem overlap_sum_identity {I : Type*} [Fintype I] (P Y : Matrix N N ℂ)
    (hP : P.IsHermitian) (hP2 : P * P = P) (hY : Y.IsHermitian)
    (w : I → N → ℂ) (hY2 : Y * Y = ∑ i, columnOuter (w i) (w i)) :
    hsSquare (P * Y) = ∑ i, (star (P *ᵥ w i) ⬝ᵥ (P *ᵥ w i)).re := by
  calc
    _ = (P * (Y * Y)).trace.re := by
      unfold hsSquare
      rw [Matrix.conjTranspose_mul, hP.eq, hY.eq]
      rw [Matrix.mul_assoc Y P (P * Y), ← Matrix.mul_assoc P P Y, hP2,
        Matrix.trace_mul_comm Y, Matrix.mul_assoc]
    _ = _ := by
      rw [hY2, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      apply sum_congr rfl
      intro i _
      rw [columnNormSq_multiply, hP.eq, hP2, trace_column_outer, realForm]

omit [DecidableEq N] in
theorem abstention_overlap_bound {I : Type*} [Fintype I] (P Y : Matrix N N ℂ)
    (hP : P.IsHermitian) (hP2 : P * P = P) (hY : Y.IsHermitian)
    (w : I → N → ℂ) (hY2 : Y * Y = ∑ i, columnOuter (w i) (w i))
    (C : I → Matrix N N ℂ) (hC : ∀ i, (C i).IsHermitian)
    (hC2 : ∀ i, (C i - C i * C i).PosSemidef)
    (hstat : ∀ i, P *ᵥ (C i *ᵥ w i) = ((1 / 8 : ℝ) : ℂ) • (P *ᵥ w i)) :
    hsSquare (P * Y) ≤ 64 * ∑ i, realForm (C i) (w i) (w i) := by
  classical
  rw [overlap_sum_identity P Y hP hP2 hY w hY2]
  have h (i : I) := projected_column_overlap P (C i) hP hP2 (hC i) (hC2 i)
    (1 / 8) (w i) (hstat i)
  have hh := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => h i
  rw [← mul_sum] at hh
  linarith only [hh]

omit [Fintype N] [DecidableEq N] in
def matrixColumn (Z : Matrix N N ℂ) (j : N) : N → ℂ := fun i => Z i j

omit [DecidableEq N] in
theorem columnOuter_sum (Z : Matrix N N ℂ) :
    ∑ j, columnOuter (matrixColumn Z j) (matrixColumn Z j) = Z * Zᴴ := by
  ext a b
  simp only [Matrix.sum_apply, columnOuter, matrixColumn, vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [DecidableEq N] in
theorem columnOuter_cap (Z : Matrix N N ℂ) (j : N) :
    (Z * Zᴴ - columnOuter (matrixColumn Z j) (matrixColumn Z j)).PosSemidef := by
  classical
  rw [← columnOuter_sum, ← sum_erase_add _ _ (mem_univ j), add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_vecMulVec_self_star _

open scoped Matrix.Norms.L2Operator in
theorem effect_square_le {C : Matrix N N ℂ} (hC : C.PosSemidef) (h₁ : (1 - C).PosSemidef) :
    (C - C * C).PosSemidef := by
  have hn : ‖C‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg C hC.nonneg).2
    (sub_nonneg.mp h₁.nonneg)
  exact (sub_nonneg.mpr (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hC.nonneg hn)).posSemidef

variable {Q A : Type*} [Fintype Q] [Fintype A]

open scoped Classical in
omit [Fintype N] in
theorem abstaining_table_is_effect (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp₁ : ∑ x, p x = 1) (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (g : Q → A) :
    (abstainingCosts p M (some g)).PosSemidef ∧
      (1 - abstainingCosts p M (some g)).PosSemidef := by
  let V : Matrix N N ℂ := ∑ x, (p x : ℂ) • M x (g x)
  change (1 - V).PosSemidef ∧ (1 - (1 - V)).PosSemidef
  constructor
  · have he : 1 - V = ∑ x, (p x : ℂ) • (1 - M x (g x)) := by
      simp only [V, smul_sub, sum_sub_distrib]
      congr 1
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hp₁, Complex.ofReal_one, one_smul]
    rw [he]
    refine Matrix.posSemidef_sum _ fun x _ => ?_
    have hh : (1 - M x (g x)).PosSemidef := by
      rw [← (hM x).2, ← sum_erase_add _ _ (mem_univ (g x)), add_sub_cancel_right]
      exact Matrix.posSemidef_sum _ fun a _ => (hM x).1 a
    change (p x • (1 - M x (g x))).PosSemidef
    exact hh.smul (hp x)
  · rw [sub_sub_cancel]
    refine Matrix.posSemidef_sum _ fun x _ => ?_
    change (p x • M x (g x)).PosSemidef
    exact ((hM x).1 (g x)).smul (hp x)

set_option maxHeartbeats 350000 in
-- The finite rank-one expansion and real-order matrix instances take extra elaboration.
open scoped Classical in
theorem optimal_abstention_overlap (ρ : Matrix N N ℂ)
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hopt : ∀ V, Ensemble ρ V → ensembleCost (abstainingCosts p M) W ≤
      ensembleCost (abstainingCosts p M) V) :
    let Y := CFC.sqrt (∑ g : Q → A, W (some g))
    let Z := CFC.sqrt (W none)
    ∃ P : Matrix N N ℂ, P.IsHermitian ∧ P * P = P ∧ P * Z = Z ∧ Z * P = Z ∧
      hsSquare (P * Y) ≤ 64 * ∑ g : Q → A,
        (abstainingCosts p M (some g) * W (some g)).trace.re := by
  let C := abstainingCosts p M
  let Y := CFC.sqrt (∑ g : Q → A, W (some g))
  let Z := CFC.sqrt (W none)
  have hZ : Z.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hY : Y.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hZ2 : Z * Z = W none := CFC.sqrt_mul_sqrt_self _ (hW.1 none).nonneg
  obtain ⟨P, hP, hP2, hPZ, hZP, hker⟩ := exists_abstention_support hZ
  refine ⟨P, hP, hP2, hPZ, hZP, ?_⟩
  let T (g : Q → A) := CFC.sqrt (W (some g))
  let w (i : (Q → A) × N) := matrixColumn (T i.1) i.2
  have hT (g : Q → A) : T g * (T g)ᴴ = W (some g) := by
    have hh : (T g).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
    rw [hh.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hW.1 (some g)).nonneg
  have hY2 : Y * Y = ∑ i, columnOuter (w i) (w i) := by
    have hh : (∑ g : Q → A, W (some g)).PosSemidef :=
      Matrix.posSemidef_sum _ fun g _ => hW.1 (some g)
    change CFC.sqrt _ * CFC.sqrt _ = _
    rw [CFC.sqrt_mul_sqrt_self _ hh.nonneg]
    simp only [Fintype.sum_prod_type, w, columnOuter_sum, hT]
  have hc (g : Q → A) := abstaining_table_is_effect p hp hp₁ M hM g
  have hstat (i : (Q → A) × N) :
      P *ᵥ (C (some i.1) *ᵥ w i) = ((1 / 8 : ℝ) : ℂ) • (P *ᵥ w i) := by
    have hcap : (W (some i.1) - columnOuter (w i) (w i)).PosSemidef :=
      (hT i.1) ▸ columnOuter_cap (T i.1) i.2
    exact optimal_column_support_projection ρ C W hW hopt (Option.some_ne_none _)
      (hc i.1).1.isHermitian (1 / 8) rfl (w i) hcap Z P hZ hZ2 hker
  have hb := abstention_overlap_bound P Y hP hP2 hY.isHermitian w hY2
    (fun i => C (some i.1)) (fun i => (hc i.1).1.isHermitian)
    (fun i => effect_square_le (hc i.1).1 (hc i.1).2) hstat
  have hcost : (∑ i : (Q → A) × N, realForm (C (some i.1)) (w i) (w i)) =
      ∑ g : Q → A, (C (some g) * W (some g)).trace.re := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun g _ => ?_
    rw [← hT g, ← columnOuter_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    simp only [w, trace_column_outer, realForm]
  rwa [hcost] at hb

end Papers.LowTotalDegree.BCSHalting
