module

public import Papers.LowTotalDegree.BCSHalting.ALTDilationFunctional
public import Papers.LowTotalDegree.BCSHalting.ALTTheorem34
public import Papers.LowTotalDegree.BCSHalting.ALTOrthogonalCoverage
import Mathlib.Tactic

/-! Simultaneous signed spectral coarea on the actual rectangular stack.
Full dimension controls the average, so singular-value clipping is
unnecessary for the covering-family bound. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTIntertwiningCoarea

open Matrix Round ALTStretchRectBlocks ALTDilationFunctional ALTFullCoarea ALTHermitianCoarea
open ALTMatrixCoarea ALTTheorem34 ALTNormalizedCoarea ALTOrthogonalCoverage
open ALTTraceCoverage SlofstraSixRows
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {h k s : Type} [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s]

local notation "H" => Matrix h h ℂ
local notation "K" => Matrix k k ℂ
local notation "S" => Matrix (h ⊕ k) (h ⊕ k) ℂ
local notation "A" => Matrix k h ℂ

omit [DecidableEq h] [DecidableEq k] in
theorem frobenius_sq_entries_rect (X : A) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (X i j) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Complex.sq_norm]
  · positivity

theorem norm_sq_off_diag (F : A) (G : Matrix h k ℂ) :
    ‖(Matrix.fromBlocks 0 G F 0 : S)‖ ^ 2 = ‖G‖ ^ 2 + ‖F‖ ^ 2 := by
  rw [ALTHermitianLipschitz.frobenius_sq_entries, frobenius_sq_entries_rect,
    frobenius_sq_entries_rect]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Complex.normSq_zero,
    Finset.sum_const_zero, zero_add, add_zero]

omit [DecidableEq h] [DecidableEq k] in
theorem rect_adj_sq (F : A) : ‖Fᴴ‖ ^ 2 = ‖F‖ ^ 2 := by
  simp_rw [frobenius_sq_entries_rect, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.normSq_conj]
  rw [Finset.sum_comm]

omit [DecidableEq h] in
theorem rect_unitary_mul (V : unitary K) (F : A) : ‖(V : K) * F‖ = ‖F‖ := by
  classical
  rw [← embed_hs ((V : K) * F), ← diag_mul_embed (1 : unitary H) V,
    frobenius_unitary_mul, embed_hs]

omit [DecidableEq k] in
theorem rect_mul_unitary (U : unitary H) (F : A) : ‖F * (U : H)‖ = ‖F‖ := by
  classical
  rw [← embed_hs (F * (U : H)), ← embed_mul_diag U (1 : unitary K),
    frobenius_mul_unitary, embed_hs]

theorem dilation_comm_sq (U : unitary H) (V : unitary K) (F : A) :
    ‖(diagonalUnitary U V : S) * dilation F - dilation F * (diagonalUnitary U V : S)‖ ^ 2 =
      2 * ‖(V : K) * F - F * (U : H)‖ ^ 2 := by
  let X := (V : K) * F - F * (U : H)
  let G := (U : H) * Fᴴ - Fᴴ * (V : K)
  have hM : (diagonalUnitary U V : S) * dilation F -
      dilation F * (diagonalUnitary U V : S) = Matrix.fromBlocks 0 G X 0 := by
    unfold diagonalUnitary dilation G X
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    ext (i | i) (l | l) <;> simp [Matrix.sub_apply]
  have hG : G = (U : H) * Xᴴ * (V : K) := by
    have hU : (U : H) * (U : H)ᴴ = 1 := Unitary.coe_mul_star_self U
    have hV : (V : K)ᴴ * (V : K) = 1 := Unitary.coe_star_mul_self V
    unfold G X
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [Matrix.mul_assoc (U : H), Matrix.mul_assoc Fᴴ, hV, Matrix.mul_one]
    · rw [← Matrix.mul_assoc (U : H), hU, Matrix.one_mul]
  rw [hM, norm_sq_off_diag, hG, rect_mul_unitary, rect_unitary_mul, rect_adj_sq, two_mul]

theorem energy_dilation (U : s → unitary H) (V : s → unitary K) (F : A) :
    energy (fun i => diagonalUnitary (U i) (V i)) (dilation F) =
      2 * ∑ i, ‖(V i : K) * F - F * (U i : H)‖ ^ 2 := by
  simp only [energy, dilation_comm_sq, Finset.mul_sum]

theorem energy_neg {n : Type} [Fintype n] [DecidableEq n]
    (U : s → unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) : energy U (-X) = energy U X := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [show -((U i : Matrix n n ℂ) * X) - -(X * (U i : Matrix n n ℂ)) =
      -((U i : Matrix n n ℂ) * X - X * (U i : Matrix n n ℂ)) by abel, norm_neg]

theorem energy_sub_le {n : Type} [Fintype n] [DecidableEq n]
    (U : s → unitary (Matrix n n ℂ)) (X Y : Matrix n n ℂ) :
    energy U (X - Y) ≤ 2 * (energy U X + energy U Y) := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let CX := (U i : Matrix n n ℂ) * X - X * (U i : Matrix n n ℂ)
  let CY := (U i : Matrix n n ℂ) * Y - Y * (U i : Matrix n n ℂ)
  have he : (U i : Matrix n n ℂ) * (X - Y) - (X - Y) * (U i : Matrix n n ℂ) = CX - CY := by
    unfold CX CY
    noncomm_ring
  rw [he]
  change ‖CX - CY‖ ^ 2 ≤ 2 * (‖CX‖ ^ 2 + ‖CY‖ ^ 2)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le CX CY) 2
  nlinarith [sq_nonneg (‖CX‖ - ‖CY‖)]

theorem raw_coarea_numerics (N d l x : ℝ) (hN : 0 ≤ N) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hx : 0 ≤ x) (hNd : N ≤ 4 * d) :
    √(2 * N * l) * √(16 * l * d * x) ≤ 16 * l * d * √x := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * N * l),
    Real.sq_sqrt (by positivity : 0 ≤ 16 * l * d * x)]
  rw [mul_pow, Real.sq_sqrt hx]
  nlinarith only [mul_le_mul_of_nonneg_right hNd
    (by positivity : 0 ≤ 32 * l ^ 2 * d * x), show 0 ≤ l ^ 2 * d ^ 2 * x by positivity]

set_option maxHeartbeats 700000 in
-- The common dilation and normalization create several large reducible matrix terms.
theorem exists_rect_cut [Nonempty h] [Nonempty s]
    (U : s → unitary H) (V : s → unitary K) (F : A)
    (hDim : Fintype.card k ≤ 3 * Fintype.card h)
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 4) :
    ∃ b, a < b ∧ b ≤ 2 * a ∧
      IsProj ((rectCut F b)ᴴ * rectCut F b) ∧
      normalizedTrace (1 - (rectCut F b)ᴴ * rectCut F b) ≤
        deficit (Matrix.posSemidef_conjTranspose_mul_self F) / Fintype.card h + 4 * a ∧
      a * intertwining U V (rectCut F b) ≤ 4 * √(intertwining U V F) := by
  let W (i : s) := diagonalUnitary (U i) (V i)
  let D := dilation F
  have hD : D.IsHermitian := dilation_hermitian F
  let X (i : Bool) : S := if i then D else -D
  let hX (i : Bool) : (X i).IsHermitian := by
    cases i <;> simp [X, hD, hD.neg]
  obtain ⟨b, hb, hb', hEnergy⟩ :=
    exists_full_hermitian_threshold W X hX a (2 * a) (by linarith)
  have h0 := ha.trans hb
  have hS := rectCut_source F b h0
  refine ⟨b, hb, hb', ?_, ?_, ?_⟩
  · rw [hS]; exact spectralCut_isProj _ _
  · rw [hS]
    exact (normalized_cutoff_loss _ _ b h0.le (by linarith)).trans (by linarith)
  let N : ℝ := Fintype.card (h ⊕ k)
  let d : ℝ := Fintype.card h
  let l : ℝ := Fintype.card s
  have hd : 0 < d := by unfold d; exact_mod_cast (Fintype.card_pos (α := h))
  have hl : 0 < l := by unfold l; exact_mod_cast (Fintype.card_pos (α := s))
  have hDim' : N ≤ 4 * d := by
    have hh : (Fintype.card k : ℝ) ≤ 3 * Fintype.card h := by exact_mod_cast hDim
    dsimp [N, d]
    rw [Fintype.card_sum, Nat.cast_add]
    linarith
  let I (Y : A) := intertwining U V Y
  have hRaw (Y : A) : energy W (dilation Y) = 8 * l * d * I Y := by
    rw [energy_dilation U V Y]
    unfold I intertwining
    change _ = _ * (_ / (4 * l * d))
    field_simp [hd.ne', hl.ne']
    ring
  have hI : 0 ≤ I F := by
    unfold I intertwining
    positivity
  have hSumCuts :
      a * (energy W (spectralCut hD b) + energy W (spectralCut hD.neg b)) ≤
        √(2 * N * l) * √(16 * l * d * I F) := by
    have hev : (∑ i, energy W (X i)) = 16 * l * d * I F := by
      simp only [Fintype.sum_bool, X, Bool.false_eq_true, ite_false, ite_true, energy_neg]
      change energy W (dilation F) + energy W (dilation F) = _
      rw [hRaw]
      ring
    rw [hev] at hEnergy
    have hSum : (∑ i, energy W (spectralCut (hX i) b)) =
        energy W (spectralCut hD b) + energy W (spectralCut hD.neg b) := by
      rw [Fintype.sum_bool, add_comm]
    rw [hSum, show 2 * a - a = a by ring] at hEnergy
    simpa only [Fintype.card_bool, Nat.cast_ofNat, N, l] using hEnergy
  have hSign : spectralCut hD b - spectralCut hD.neg b = dilation (rectCut F b) :=
    (signed_cut_cfc D hD b).trans (signed_dilation F b h0)
  have hYEnergy := energy_sub_le W (spectralCut hD b) (spectralCut hD.neg b)
  rw [hSign, hRaw] at hYEnergy
  have hEst := hSumCuts.trans
    (raw_coarea_numerics N d l (I F) (by positivity) hd.le hl.le hI hDim')
  let eCuts := energy W (spectralCut hD b) + energy W (spectralCut hD.neg b)
  have hLeft : a * (8 * l * d * I (rectCut F b)) ≤ a * (2 * eCuts) :=
    mul_le_mul_of_nonneg_left hYEnergy ha.le
  have hFinal : 8 * l * d * (a * I (rectCut F b)) ≤ 8 * l * d * (4 * √(I F)) := calc
    _ = a * (8 * l * d * I (rectCut F b)) := by ring
    _ ≤ a * (2 * eCuts) := hLeft
    _ = 2 * (a * eCuts) := by ring
    _ ≤ 2 * (16 * l * d * √(I F)) := mul_le_mul_of_nonneg_left hEst (by norm_num)
    _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 8 * l * d)).mp hFinal

end Papers.LowTotalDegree.BCSHalting.ALTIntertwiningCoarea
