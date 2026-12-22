module

public import Papers.LowTotalDegree.BCSHalting.EnsembleOptimization
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Algebra for testing first variations of the optimum using two-column rotations. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

/-- A cost of a normalized two-column perturbation with a nonzero linear
coefficient cannot attain its minimum at zero. -/
theorem normalized_quadratic_stationarity {a b c : ℝ}
    (h : ∀ t : ℝ, a ≤ (a + 2 * b * t + c * t ^ 2) / (1 + t ^ 2)) :
    b = 0 := by
  let f (t : ℝ) := 2 * b * t + (c - a) * t ^ 2
  have hmin : IsMinOn f Set.univ 0 := by
    intro t _
    have ht := (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mp (h t)
    change 2 * b * 0 + (c - a) * (0 : ℝ) ^ 2 ≤ 2 * b * t + (c - a) * t ^ 2
    linarith only [ht]
  have hd : HasDerivAt f (2 * b) 0 := by
    unfold f
    convert (HasDerivAt.const_mul (2 * b) (hasDerivAt_id (0 : ℝ))).add
      (HasDerivAt.const_mul (c - a) (HasDerivAt.pow (hasDerivAt_id (0 : ℝ)) 2)) using 1 <;>
        first | rfl | simp
  have hz := (hmin.isLocalMin (by simp)).hasDerivAt_eq_zero hd
  linarith only [hz]

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N L : Type*} [Fintype N] [Fintype L]

/-- Replace positive parts of two ensemble cells with new positive parts of the
same combined mass. This is an admissible variation even on a singular state. -/
theorem optimal_ensemble_replace_pair (ρ : Matrix N N ℂ)
    (C W : L → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost C W ≤ ensembleCost C V)
    {i j : L} (hij : i ≠ j)
    (D E D' E' : Matrix N N ℂ)
    (hCapD : (W i - D).PosSemidef) (hCapE : (W j - E).PosSemidef)
    (hD' : D'.PosSemidef) (hE' : E'.PosSemidef) (hsum : D' + E' = D + E) :
    (C i * D).trace.re + (C j * E).trace.re ≤
      (C i * D').trace.re + (C j * E').trace.re := by
  classical
  let A (l : L) : Matrix N N ℂ := if l = i then D' - D else 0
  let B (l : L) : Matrix N N ℂ := if l = j then E' - E else 0
  let V (l : L) := W l + A l + B l
  have hV : Ensemble ρ V := by
    constructor
    · intro l
      by_cases hi : l = i
      · subst l
        have he : V i = (W i - D) + D' := by
          simp [V, A, B, hij]
          abel
        rw [he]
        exact hCapD.add hD'
      by_cases hj : l = j
      · subst l
        have he : V j = (W j - E) + E' := by
          simp [V, A, B, hij.symm]
          abel
        rw [he]
        exact hCapE.add hE'
      · simpa [V, A, B, hi, hj] using hW.1 l
    · have hz : D' - D + (E' - E) = 0 := by
        calc
          _ = D' + E' - (D + E) := by abel
          _ = 0 := by rw [hsum, sub_self]
      simp only [V, sum_add_distrib, hW.2]
      simp [A, B, add_assoc, hz]
  have h := hmin V hV
  have hSlot (k : L) (Z : Matrix N N ℂ) :
      (∑ l, (C l * (if l = k then Z else 0)).trace.re) = (C k * Z).trace.re := by
    calc
      _ = ∑ l, if l = k then (C k * Z).trace.re else 0 := by
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : l = k
        · subst l
          simp
        · simp [hl]
      _ = _ := by simp
  simp only [ensembleCost, V, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    sum_add_distrib, A, B, hSlot, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith only [h]

omit [Fintype N] [Fintype L] in
def columnOuter (w r : N → ℂ) : Matrix N N ℂ := vecMulVec w (star r)

omit [Fintype N] [Fintype L] in
theorem column_rotation_expansion (w r : N → ℂ) (t : ℝ) :
    columnOuter (w + (t : ℂ) • r) (w + (t : ℂ) • r) =
      columnOuter w w + (t : ℂ) • (columnOuter w r + columnOuter r w) +
        ((t ^ 2 : ℝ) : ℂ) • columnOuter r r := by
  ext i j
  simp only [columnOuter, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_add, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring

omit [Fintype N] [Fintype L] in
theorem column_rotation_expansion_sub (w r : N → ℂ) (t : ℝ) :
    columnOuter (r - (t : ℂ) • w) (r - (t : ℂ) • w) =
      columnOuter r r - (t : ℂ) • (columnOuter w r + columnOuter r w) +
        ((t ^ 2 : ℝ) : ℂ) • columnOuter w w := by
  ext i j
  simp only [columnOuter, vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_sub, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring

theorem optimal_columns_cross_trace (ρ : Matrix N N ℂ)
    (C W : L → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost C W ≤ ensembleCost C V)
    {i j : L} (hij : i ≠ j) (w r : N → ℂ)
    (hw : (W i - columnOuter w w).PosSemidef)
    (hr : (W j - columnOuter r r).PosSemidef) :
    ((C i - C j) * (columnOuter w r + columnOuter r w)).trace.re = 0 := by
  let D := columnOuter w w
  let E := columnOuter r r
  let H := columnOuter w r + columnOuter r w
  let a := (C i * D).trace.re + (C j * E).trace.re
  let b := ((C i - C j) * H).trace.re
  let c := (C i * E).trace.re + (C j * D).trace.re
  have h (t : ℝ) : a ≤ (a + 2 * (b / 2) * t + c * t ^ 2) / (1 + t ^ 2) := by
    let k : ℝ := (1 + t ^ 2)⁻¹
    have hk : 0 ≤ k := by positivity
    let D' := (k : ℂ) • columnOuter (w + (t : ℂ) • r) (w + (t : ℂ) • r)
    let E' := (k : ℂ) • columnOuter (r - (t : ℂ) • w) (r - (t : ℂ) • w)
    have hd' : D'.PosSemidef := by
      change (k • vecMulVec _ (star _)).PosSemidef
      exact (Matrix.posSemidef_vecMulVec_self_star _).smul hk
    have he' : E'.PosSemidef := by
      change (k • vecMulVec _ (star _)).PosSemidef
      exact (Matrix.posSemidef_vecMulVec_self_star _).smul hk
    have hDE : D' + E' = D + E := by
      simp only [D', E', column_rotation_expansion, column_rotation_expansion_sub]
      change (k : ℂ) • (D + (t : ℂ) • H + ((t ^ 2 : ℝ) : ℂ) • E) +
        (k : ℂ) • (E - (t : ℂ) • H + ((t ^ 2 : ℝ) : ℂ) • D) = _
      ext x y
      have hkt : (k : ℂ) * (1 + (t : ℂ) ^ 2) = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
          ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (1 + t ^ 2 : ℝ) ≠ 0),
          Complex.ofReal_one]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_pow]
      linear_combination (D x y + E x y) * hkt
    have ho := optimal_ensemble_replace_pair ρ C W hW hmin hij D E D' E' hw hr hd' he' hDE
    change a ≤ _ at ho
    simp only [D', E', column_rotation_expansion, column_rotation_expansion_sub] at ho
    change a ≤
      (C i * ((k : ℂ) • (D + (t : ℂ) • H + ((t ^ 2 : ℝ) : ℂ) • E))).trace.re +
      (C j * ((k : ℂ) • (E - (t : ℂ) • H + ((t ^ 2 : ℝ) : ℂ) • D))).trace.re at ho
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ho
    rw [div_eq_mul_inv]
    change a ≤ (a + 2 * (b / 2) * t + c * t ^ 2) * k
    simp only [a, b, c, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    nlinarith only [ho]
  have hz := normalized_quadratic_stationarity h
  change b = 0
  linarith only [hz]

omit [Fintype L] in
theorem trace_column_outer (H : Matrix N N ℂ) (w r : N → ℂ) :
    (H * columnOuter w r).trace = star r ⬝ᵥ (H *ᵥ w) := by
  simp only [columnOuter, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- An arbitrary relative phase is allowed; both components of the mixed
matrix element must therefore vanish at the optimum. -/
theorem optimal_columns_orthogonal_cost (ρ : Matrix N N ℂ)
    (C W : L → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost C W ≤ ensembleCost C V)
    {i j : L} (hij : i ≠ j) (hc : (C i - C j).IsHermitian) (w r : N → ℂ)
    (hw : (W i - columnOuter w w).PosSemidef)
    (hr : (W j - columnOuter r r).PosSemidef) :
    star r ⬝ᵥ ((C i - C j) *ᵥ w) = 0 := by
  let H := C i - C j
  have hre (v : N → ℂ) (hv : (W i - columnOuter v v).PosSemidef) :
      (star r ⬝ᵥ (H *ᵥ v)).re = 0 := by
    have h := optimal_columns_cross_trace ρ C W hW hmin hij v r hv hr
    change (H * (columnOuter v r + columnOuter r v)).trace.re = 0 at h
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, trace_column_outer,
      trace_column_outer, ← hc.star_dotProduct_mulVec_comm r v] at h
    simp only [Complex.star_def, Complex.conj_re] at h
    linarith only [h]
  have he : columnOuter (Complex.I • w) (Complex.I • w) = columnOuter w w := by
    ext a b
    simp only [columnOuter, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
      star_mul, Complex.star_def, Complex.conj_I]
    linear_combination -(w a * (starRingEnd ℂ) (w b)) * Complex.I_mul_I
  have hreal := hre w hw
  have him := hre (Complex.I • w) (he.symm ▸ hw)
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at him
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at him
  exact Complex.ext (by simpa using hreal) (by simpa using him)

/-- The square-root support of the second component annihilates the cost
difference applied to a column assigned to the first component. -/
theorem optimal_column_support_annihilates (ρ : Matrix N N ℂ)
    (C W : L → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost C W ≤ ensembleCost C V)
    {i j : L} (hij : i ≠ j) (hc : (C i - C j).IsHermitian) (w : N → ℂ)
    (hw : (W i - columnOuter w w).PosSemidef)
    (Z : Matrix N N ℂ) (hZ : Z.PosSemidef) (hZj : Z * Z = W j) :
    Z *ᵥ ((C i - C j) *ᵥ w) = 0 := by
  let v := (C i - C j) *ᵥ w
  apply dotProduct_star_self_eq_zero.mp
  let r := Z *ᵥ (Z *ᵥ v)
  have hz : star r ⬝ᵥ v = 0 := by
    by_cases hr : r = 0
    · simp [hr]
    obtain ⟨s, hs, hpos, _⟩ := extract_rank_one hZ hr ⟨Z *ᵥ v, rfl⟩
    let t := √s
    have ht : 0 < t := Real.sqrt_pos.2 hs
    have he : columnOuter ((t : ℂ) • r) ((t : ℂ) • r) =
        (s : ℂ) • vecMulVec r (star r) := by
      simp only [columnOuter, star_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, ← Complex.ofReal_mul]
      rw [← pow_two, Real.sq_sqrt hs.le]
    rw [← he, hZj] at hpos
    have ho := optimal_columns_orthogonal_cost ρ C W hW hmin hij hc w ((t : ℂ) • r) hw hpos
    change star ((t : ℂ) • r) ⬝ᵥ v = 0 at ho
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul] at ho
    exact (mul_eq_zero.mp ho).resolve_left (Complex.ofReal_ne_zero.mpr ht.ne')
  change star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = 0
  have he : star r ⬝ᵥ v = star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by
    change star (Z *ᵥ (Z *ᵥ v)) ⬝ᵥ v = _
    rw [Matrix.star_mulVec, hZ.isHermitian.eq]
    exact (Matrix.dotProduct_mulVec _ _ _).symm
  exact he ▸ hz

/-- The stationarity identity in (e3), for any matrix that vanishes on
the kernel of the abstention coefficient square root. -/
theorem optimal_column_support_projection [DecidableEq N] (ρ : Matrix N N ℂ)
    (C W : L → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost C W ≤ ensembleCost C V)
    {i j : L} (hij : i ≠ j) (hc : (C i).IsHermitian) (η : ℝ)
    (hCj : C j = (η : ℂ) • 1) (w : N → ℂ)
    (hw : (W i - columnOuter w w).PosSemidef)
    (Z P : Matrix N N ℂ) (hZ : Z.PosSemidef) (hZj : Z * Z = W j)
    (hker : ∀ v, Z *ᵥ v = 0 → P *ᵥ v = 0) :
    P *ᵥ (C i *ᵥ w) = (η : ℂ) • (P *ᵥ w) := by
  have hreal : (C j).IsHermitian := by
    rw [hCj]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have h := hker _ (optimal_column_support_annihilates ρ C W hW hmin hij (hc.sub hreal)
    w hw Z hZ hZj)
  rw [hCj, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h
  exact h

end Papers.LowTotalDegree.BCSHalting
