module

public import Papers.LowTotalDegree.BCSHalting.ALTStretchLogDet
public import Papers.LowTotalDegree.BCSHalting.ALTStretchCube
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace
import Mathlib.Tactic

/-! Deterministic stretch choice for an actual finite projection partition. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStretchChoice

open Matrix ALTStretchProjection ALTStretchTrace ALTPartitionStretch ALTStretchLogDet
open ALTStretchCube ALTTraceCoverage ALTProjectionThreshold ALTProjectionTrace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n j : Type} [Fintype n] [DecidableEq n] [Fintype j]

local notation "Mat" => Matrix n n ℂ

theorem blockExp_single [DecidableEq j] (t x : ℝ) (E : j → Mat) (hE : Partition E) (i : j) :
    blockExp t E (Function.update (fun _ => 0) i x) =
      stretchMultiplier (E i) (Real.exp (t * x)) := by
  have hS : (∑ l ∈ Finset.univ.erase i, E l) = 1 - E i := by
    have h := hE.complete
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    exact eq_sub_of_add_eq' h
  unfold blockExp weighted stretchMultiplier
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  dsimp only
  rw [Function.update_self]
  have h : (∑ l ∈ Finset.univ.erase i,
      Real.exp (t * Function.update (fun _ => (0 : ℝ)) i x l) • E l) =
      ∑ l ∈ Finset.univ.erase i, E l := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), mul_zero, Real.exp_zero, one_smul]
  rw [h, hS, sub_smul, one_smul]
  abel

theorem blockStretch_update [DecidableEq j] (t x : ℝ) (E : j → Mat) (hE : Partition E)
    (Y : Mat) (a : j → ℝ) (i : j) :
    blockStretch t E Y (Function.update a i x) =
      stretch t (E i) (blockStretch t E Y (Function.update a i 0)) x := by
  have ha : Function.update a i x = fun l =>
      Function.update (fun _ => (0 : ℝ)) i x l + Function.update a i 0 l := by
    funext l
    by_cases hl : l = i
    · subst l; simp
    · simp [Function.update_of_ne hl]
  conv_lhs => rw [ha]
  unfold blockStretch
  rw [← blockExp_mul t E hE, blockExp_single t x E hE i, Matrix.mul_assoc]
  rfl

theorem blockStretch_gram_pos (t : ℝ) (E : j → Mat) (hE : Partition E) (P Y : Mat)
    (hP : Yᴴ * Y = P) (hP₂ : P * P = P) (a : j → ℝ) :
    (ALTStretchProjection.gram P (blockStretch t E Y a)).PosDef :=
  gram_stretched_posDef P Y _ hP hP₂ (blockExp_unit t E hE a)

theorem blockStretch_range_proj (t : ℝ) (E : j → Mat) (hE : Partition E) (P Y : Mat)
    (hP : Yᴴ * Y = P) (hP₂ : P * P = P) (a : j → ℝ) :
    (rangeProjection P (blockStretch t E Y a))ᴴ = rangeProjection P (blockStretch t E Y a) ∧
    rangeProjection P (blockStretch t E Y a) * rangeProjection P (blockStretch t E Y a) =
      rangeProjection P (blockStretch t E Y a) := by
  have hH : Pᴴ = P := (hP ▸ Matrix.posSemidef_conjTranspose_mul_self Y).isHermitian.eq
  have hC : blockStretch t E Y a * P = blockStretch t E Y a := by
    unfold blockStretch
    rw [Matrix.mul_assoc, mulVec_source_projection P Y hP hP₂]
  exact rangeProjection_isProj P _ hH hC hP₂ (blockGram_unit t E hE P Y hP hP₂ a)

theorem exists_stretch_small_leakage [Nonempty j]
    (t : ℝ) (ht : 0 < t) (E : j → Mat) (hE : Partition E) (P Y : Mat)
    (hP : Yᴴ * Y = P) (hP₂ : P * P = P) :
    ∃ a : j → ℝ, (∀ i, a i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∑ i, leakage (E i) (rangeProjection P (blockStretch t E Y a))) ≤
        ((Fintype.card n : ℝ) / 2 + 1) / (2 * t) := by
  classical
  let X (a : j → ℝ) := blockStretch t E Y a
  let p (a : j → ℝ) := rangeProjection P (X a)
  let F (a : j → ℝ) := Real.log ((ALTStretchProjection.gram P (X a)).det.re) / (2 * t)
  let L (a : j → ℝ) (i : j) := traceR (E i * p a)
  let M (a : j → ℝ) (i : j) := leakage (E i) (p a)
  let B (i : j) := traceR (E i)
  have hXP (a : j → ℝ) := blockStretch_gram_pos t E hE P Y hP hP₂ a
  have hContX : Continuous X := by unfold X blockStretch blockExp weighted; fun_prop
  have hContD : Continuous (fun a => ((ALTStretchProjection.gram P (X a)).det).re) := by
    unfold ALTStretchProjection.gram
    fun_prop
  have hF : Continuous F := by
    unfold F
    exact (hContD.log (fun a => (det_re_pos _ (hXP a)).ne')).div_const _
  have hBounds (a : j → ℝ) (i : j) : 0 ≤ L a i ∧ L a i ≤ B i := by
    obtain ⟨hpa, hpa₂⟩ := blockStretch_range_proj t E hE P Y hP hP₂ a
    exact ⟨Comparison.re_trace_mul_nonneg (projection_pos _ (hE.hermitian i) (hE.idem i))
      (projection_pos _ hpa hpa₂),
      trace_overlap_le_left _ _ (hE.hermitian i) (hE.idem i) hpa hpa₂⟩
  have hh : 2 * t ≠ 0 := by positivity
  have hCoord (a : j → ℝ) (i : j) (x : ℝ) :
      X (Function.update a i x) = stretch t (E i) (X (Function.update a i 0)) x :=
    blockStretch_update t x E hE Y a i
  have hF' (a : j → ℝ) (i : j) (x : ℝ) :
      HasDerivAt (fun y => F (Function.update a i y)) (L (Function.update a i x) i) x := by
    have h := stretch_logdet_deriv P (E i) (X (Function.update a i 0))
      (hE.hermitian i) (hE.idem i) t x (by rw [← hCoord]; exact hXP _)
    have hd (y : ℝ) : F (Function.update a i y) =
        Real.log ((ALTStretchProjection.gram P
          (stretch t (E i) (X (Function.update a i 0)) y)).det.re) / (2 * t) := by
      change Real.log ((ALTStretchProjection.gram P (X (Function.update a i y))).det.re) / _ = _
      rw [hCoord]
    have hAt : L (Function.update a i x) i =
        traceR (E i * rangeProjection P (stretch t (E i) (X (Function.update a i 0)) x)) := by
      change traceR (E i * rangeProjection P (X (Function.update a i x))) = _
      rw [hCoord]
    rw [funext hd, hAt]
    convert h.div_const (2 * t) using 1
    rw [mul_comm (2 * t), mul_div_cancel_right₀ _ hh]
  have hL' (a : j → ℝ) (i : j) (x : ℝ) :
      HasDerivAt (fun y => L (Function.update a i y) i)
        (2 * t * M (Function.update a i x) i) x := by
    have h := stretch_trace_hasDerivAt P (E i) (X (Function.update a i 0))
      (hE.hermitian i) (hE.idem i) t x (by rw [← hCoord]; exact (hXP _).isUnit)
    have hd (y : ℝ) : L (Function.update a i y) i =
        traceR (E i * rangeProjection P (stretch t (E i) (X (Function.update a i 0)) y)) := by
      change traceR (E i * rangeProjection P (X (Function.update a i y))) = _
      rw [hCoord]
    have hm : M (Function.update a i x) i =
        leakage (E i) (rangeProjection P (stretch t (E i) (X (Function.update a i 0)) x)) := by
      change leakage (E i) (rangeProjection P (X (Function.update a i x))) = _
      rw [hCoord]
    rw [funext hd, hm]
    exact h
  obtain ⟨a, ha, hb⟩ := exists_small_curvature F L M B t hF hBounds hF' hL'
  have hB : ∑ i, B i = Fintype.card n := by
    unfold B traceR
    rw [← Complex.re_sum, ← Matrix.trace_sum, hE.complete]
    simp
  refine ⟨a, ha, (le_div_iff₀ (by positivity : 0 < 2 * t)).mpr ?_⟩
  rwa [mul_comm, ← hB]

end Papers.LowTotalDegree.BCSHalting.ALTStretchChoice
