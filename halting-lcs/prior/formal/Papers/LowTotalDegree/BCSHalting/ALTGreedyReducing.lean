module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyCorrection
public import Papers.LowTotalDegree.BCSHalting.ALTSignedMatrixFamily
import Mathlib.Tactic

/-! Polar completions on a genuine orthogonal partition give a nearby
reducing tuple on the same matrix space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyReducing

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea ALTGreedyCorrection
open ALTTraceCoverage ALTProjectionThreshold ALTRectEnergy
open ALTGreedyWitness ALTTheorem35
open CornerWordTransport PolarCornerBothSides
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k I : Type} [Fintype d] [DecidableEq d] [Fintype k] [Fintype I]
local notation "M" => Matrix d d ℂ
local notation "comm" => ALTResolventAlgebra.commutator

theorem norm_sum_orthogonal (X : I → M)
    (hX : ∀ i l, i ≠ l → (X i)ᴴ * X l = 0) :
    ‖∑ i, X i‖ ^ 2 = ∑ i, ‖X i‖ ^ 2 := by
  classical
  simp_rw [frobenius_sq_trace, Matrix.conjTranspose_sum]
  have he : (∑ i, (X i)ᴴ) * (∑ i, X i) = ∑ i, (X i)ᴴ * X i := by
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    intro l _ hil
    exact hX i l hil.symm
  rw [he, Matrix.trace_sum, Complex.re_sum]

omit [DecidableEq d] [Fintype I] in
theorem corner_orthogonal (P : I → M) (C : ∀ i, CornerUnitary (P i))
    (hP : ∀ i l, i ≠ l → P i * P l = 0) (i l : I) (hil : i ≠ l) :
    (C i).valᴴ * (C l).val = 0 := by
  have hL : (C i).valᴴ * P i = (C i).valᴴ := by
    -- In a genuine corner the projection is the unitary Gram product.
    have hh := congrArg Matrix.conjTranspose (C i).left
    have hph : (P i)ᴴ = P i := by
      rw [← (C i).gram]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian.eq
    simpa only [Matrix.conjTranspose_mul, hph] using hh
  calc
    _ = (C i).valᴴ * (P i * P l) * (C l).val := by
      rw [← Matrix.mul_assoc (C i).valᴴ (P i), hL, Matrix.mul_assoc, (C l).left]
    _ = _ := by rw [hP i l hil, Matrix.mul_zero, Matrix.zero_mul]

theorem assemble_reducing_corner (U : unitary M) (P : I → M)
    (hP : ∀ i, IsProj (P i)) (hOrth : ∀ i l, i ≠ l → P i * P l = 0)
    (hSum : (∑ i, P i) = 1) :
    ∃ W : unitary M, (∀ i, (W : M) * P i = P i * (W : M)) ∧
      ‖(U : M) - (W : M)‖ ^ 2 ≤ ∑ i, ‖comm (U : M) (P i)‖ ^ 2 := by
  classical
  choose C hC using fun i : I => exists_both_errors U (P i) (hP i).1 (hP i).2
  let A : M := ∑ i, (C i).val
  have hA : Aᴴ * A = 1 := by
    unfold A
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, ← hSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact (C i).gram
    · intro l _ hil
      exact corner_orthogonal P C hOrth i l hil.symm
  let W : unitary M := ⟨A, Matrix.mem_unitaryGroup_iff'.mpr hA⟩
  have hR (i : I) : A * P i = (C i).val := by
    unfold A
    rw [Matrix.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact (C i).right
    · intro l _ hil
      rw [← (C l).right, Matrix.mul_assoc, hOrth l i hil, Matrix.mul_zero]
  have hL (i : I) : P i * A = (C i).val := by
    unfold A
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact (C i).left
    · intro l _ hil
      rw [← (C l).left, ← Matrix.mul_assoc, hOrth i l hil.symm, Matrix.zero_mul]
  refine ⟨W, fun i => (hR i).trans (hL i).symm, ?_⟩
  let X (i : I) := P i * (U : M) - (C i).val
  have hXP (i : I) : P i * X i = X i := by
    unfold X
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, (hP i).2, (C i).left]
  have hsum : (U : M) - A = ∑ i, X i := by
    unfold X A
    rw [Finset.sum_sub_distrib, ← Matrix.sum_mul, hSum, Matrix.one_mul]
  change ‖(U : M) - A‖ ^ 2 ≤ _
  rw [hsum, norm_sum_orthogonal X]
  · exact Finset.sum_le_sum fun i _ => (hC i).2
  · intro i l hil
    have hPX : (X i)ᴴ * P i = (X i)ᴴ := by
      simpa only [Matrix.conjTranspose_mul, (hP i).1] using
        congrArg Matrix.conjTranspose (hXP i)
    calc
      _ = (X i)ᴴ * (P i * P l) * X l := by
        rw [← Matrix.mul_assoc (X i)ᴴ (P i), hPX, Matrix.mul_assoc, hXP l]
      _ = _ := by rw [hOrth i l hil, Matrix.mul_zero, Matrix.zero_mul]

theorem reducing_tuple [Nonempty k] (U : k → unitary M) (P : I → M)
    (hP : ∀ i, IsProj (P i)) (hOrth : ∀ i l, i ≠ l → P i * P l = 0)
    (hSum : (∑ i, P i) = 1) :
    ∃ W : k → unitary M, (∀ j i, (W j : M) * P i = P i * (W j : M)) ∧
      (∑ j, ‖(U j : M) - (W j : M)‖ ^ 2 / Fintype.card d) ≤
        (4 * (Fintype.card k : ℝ)) * ∑ i, normalizedEnergy U (P i) := by
  choose W hW using fun j : k => assemble_reducing_corner (U j) P hP hOrth hSum
  refine ⟨W, fun j => (hW j).1, ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hW j).2
  have hDiv := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (Fintype.card d : ℝ))
  rw [← Finset.sum_div]
  refine hDiv.trans_eq ?_
  unfold normalizedEnergy energy denom ALTResolventAlgebra.commutator
  rw [← Finset.sum_div, ← mul_div_assoc, Finset.sum_comm (s := (Finset.univ : Finset I))]
  have hK : (4 * (Fintype.card k : ℝ)) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hK]

theorem norm_comm_boundary (u P : M) (hP : IsProj P) :
    ‖comm u P‖ ^ 2 = ‖(1 - P) * u * P‖ ^ 2 + ‖P * u * (1 - P)‖ ^ 2 := by
  let X := (1 - P) * u * P
  let Y := P * u * (1 - P)
  have he : comm u P = X - Y := by
    unfold X Y ALTResolventAlgebra.commutator
    noncomm_ring
  have hXY : Yᴴ * X = 0 := by
    unfold X Y
    simp only [Matrix.conjTranspose_mul, hP.1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P (1 - P), Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  rw [he, PolarCornerError.square_difference, hXY, Matrix.trace_zero, Complex.zero_re, mul_zero,
    sub_zero]

omit [DecidableEq d] in
theorem total_projection_absorbs (P : I → M) (hP : ∀ i, IsProj (P i))
    (hOrth : ∀ i l, i ≠ l → P i * P l = 0) (i : I) :
    (∑ l, P l) * P i = P i ∧ P i * (∑ l, P l) = P i := by
  classical
  constructor
  · rw [Matrix.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact (hP i).2
    · intro j _ h
      exact hOrth j i h
  · rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact (hP i).2
    · intro j _ h
      exact hOrth i j h.symm

theorem comm_complement_le (u : M) (P : I → M) (hP : ∀ i, IsProj (P i))
    (hOrth : ∀ i l, i ≠ l → P i * P l = 0) :
    ‖comm u (1 - ∑ i, P i)‖ ^ 2 ≤ ∑ i, ‖comm u (P i)‖ ^ 2 := by
  let S := ∑ i, P i
  let C := 1 - S
  have hS : IsProj S := ALTSignedMatrixFamily.total_proj P hP hOrth
  have hC : IsProj C := hS.one_sub
  let A (i : I) := P i * u * C
  let B (i : I) := C * u * P i
  have hPC (i : I) : (1 - P i) * C = C := by
    have hh := (total_projection_absorbs P hP hOrth i).2
    change P i * S = P i at hh
    unfold C
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hh, sub_self, sub_zero]
  have hCP (i : I) : C * (1 - P i) = C := by
    simpa only [Matrix.conjTranspose_mul, hC.1, (hP i).one_sub.1] using
      congrArg Matrix.conjTranspose (hPC i)
  have h1 : (∑ i, A i) = S * u * C := by unfold A S; simp only [Matrix.sum_mul]
  have h2 : (∑ i, B i) = C * u * S := by unfold B S; rw [Matrix.mul_sum]
  have hAnorm : ‖S * u * C‖ ^ 2 = ∑ i, ‖A i‖ ^ 2 := by
    rw [← h1, norm_sum_orthogonal]
    intro i l hil
    unfold A
    simp only [Matrix.conjTranspose_mul, (hP i).1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P i) (P l), hOrth i l hil, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero]
  have hBnorm : ‖C * u * S‖ ^ 2 = ∑ i, ‖B i‖ ^ 2 := by
    rw [← h2, ← rect_adj_sq (∑ i, B i), Matrix.conjTranspose_sum, norm_sum_orthogonal]
    · simp only [rect_adj_sq]
    · intro i l hil
      simp only [Matrix.conjTranspose_conjTranspose, B, Matrix.conjTranspose_mul, (hP l).1,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P i) (P l), hOrth i l hil, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.mul_zero]
  change ‖comm u C‖ ^ 2 ≤ _
  rw [norm_comm_boundary u C hC, show 1 - C = S by unfold C; abel, hAnorm, hBnorm,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_comm_boundary u (P i) (hP i)]
  have ha : ‖A i‖ ^ 2 ≤ ‖P i * u * (1 - P i)‖ ^ 2 := by
    have h := rect_right_mul_sq_le (P i * u * (1 - P i)) C
      (by simpa only [hC.1, hC.2] using hC.one_sub.posSemidef)
    simpa only [Matrix.mul_assoc (P i * u), hPC i, A] using h
  have hb : ‖B i‖ ^ 2 ≤ ‖(1 - P i) * u * P i‖ ^ 2 := by
    have h := rect_left_mul_sq_le C ((1 - P i) * u * P i)
      (by simpa only [hC.1, hC.2] using hC.one_sub.posSemidef)
    simpa only [← Matrix.mul_assoc C, hCP i, B] using h
  linarith only [ha, hb]

set_option maxHeartbeats 2000000 in
-- Elaborating energy under the family of ambient matrix norms.
theorem energy_complement_le (U : k → unitary M) (P : I → M)
    (hP : ∀ i, IsProj (P i)) (hOrth : ∀ i l, i ≠ l → P i * P l = 0) :
    normalizedEnergy U (1 - ∑ i, P i) ≤ ∑ i, normalizedEnergy U (P i) := by
  let X (j : k) := ‖comm (U j : M) (1 - ∑ i, P i)‖ ^ 2
  let Y (j : k) (i : I) := ‖comm (U j : M) (P i)‖ ^ 2
  have he (j : k) : X j ≤ ∑ i, Y j i := by
    dsimp only [X, Y]
    let u : M := U j
    exact comm_complement_le (d := d) (I := I) u P hP hOrth
  have h : (∑ j, X j) ≤ ∑ j, ∑ i, Y j i :=
    Finset.sum_le_sum (s := (Finset.univ : Finset k)) (f := X)
      (g := fun j => ∑ i, Y j i) fun j _ => he j
  change (∑ j, X j) / denom d k ≤ ∑ i, (∑ j, Y j i) / denom d k
  rw [← Finset.sum_div, show (∑ i, ∑ j, Y j i) = ∑ j, ∑ i, Y j i from Finset.sum_comm]
  exact div_le_div_of_nonneg_right h (by unfold denom; positivity)

def withComplement {m : ℕ} (Q : Fin m → M) : Fin (m + 1) → M :=
  Fin.cases (1 - ∑ i, Q i) Q

theorem complement_partition {m : ℕ} (Q : Fin m → M)
    (hQ : ∀ i, IsProj (Q i)) (hOrth : ∀ i j, i ≠ j → Q i * Q j = 0) :
    (∀ i, IsProj (withComplement Q i)) ∧
      (∀ i j, i ≠ j → withComplement Q i * withComplement Q j = 0) ∧
        (∑ i, withComplement Q i) = 1 := by
  have hS : IsProj (∑ i, Q i) := ALTSignedMatrixFamily.total_proj Q hQ hOrth
  refine ⟨fun i => Fin.cases hS.one_sub hQ i, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i j => ?_) i
    · intro j
      refine Fin.cases (fun hh => (hh rfl).elim) (fun j _ => ?_) j
      change (1 - ∑ l, Q l) * Q j = 0
      rw [Matrix.sub_mul, Matrix.one_mul, (total_projection_absorbs Q hQ hOrth j).1, sub_self]
    · refine Fin.cases (fun _ => ?_) (fun j hij => ?_) j
      · change Q i * (1 - ∑ l, Q l) = 0
        rw [Matrix.mul_sub, Matrix.mul_one, (total_projection_absorbs Q hQ hOrth i).2, sub_self]
      · exact hOrth i j (fun he => hij (congrArg Fin.succ he))
  · rw [Fin.sum_univ_succ]
    change 1 - (∑ i, Q i) + (∑ i, Q i) = 1
    abel

set_option maxHeartbeats 700000 in
-- Large dependent matrix expressions in the repaired partition.
theorem corrected_reducing_tuple [Nonempty k] (U : k → unitary M) (R : M)
    (κ α η : ℝ) (m : ℕ) (K : CorrectedFamily U R κ α η m) :
    let Q := fun i => (K.partialIsometries i)ᴴ * K.partialIsometries i
    ∃ W : k → unitary M, (∀ j i, (W j : M) * withComplement Q i =
        withComplement Q i * (W j : M)) ∧
      (∑ j, ‖(U j : M) - (W j : M)‖ ^ 2 / Fintype.card d) ≤
        32 * (Fintype.card k : ℝ) * (∑ i, normalizedEnergy U (K.partialIsometries i)) := by
  let V := K.partialIsometries
  let Q := fun i => (V i)ᴴ * V i
  have hQ (i : Fin m) : IsProj (Q i) := (K.projections i).1
  obtain ⟨hP, hO, hS⟩ := complement_partition Q hQ K.orthogonal
  obtain ⟨W, hW, hE⟩ := reducing_tuple U (withComplement Q) hP hO hS
  refine ⟨W, hW, hE.trans ?_⟩
  have hC := energy_complement_le U Q hQ K.orthogonal
  have hP' : (∑ i, normalizedEnergy U (withComplement Q i)) ≤
      2 * (∑ i, normalizedEnergy U (Q i)) := by
    rw [Fin.sum_univ_succ]
    change normalizedEnergy U (1 - ∑ i, Q i) + (∑ i, normalizedEnergy U (Q i)) ≤ _
    linarith only [hC]
  have hQ' : (∑ i, normalizedEnergy U (Q i)) ≤ 4 * (∑ i, normalizedEnergy U (V i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => initial_energy U _ (hQ i)
  have ht := mul_le_mul_of_nonneg_left hP' (by positivity : 0 ≤ 4 * (Fintype.card k : ℝ))
  have ht' := mul_le_mul_of_nonneg_left hQ' (by positivity : 0 ≤ 8 * (Fintype.card k : ℝ))
  calc
    _ ≤ 4 * (Fintype.card k : ℝ) * (2 * (∑ i, normalizedEnergy U (Q i))) := ht
    _ = 8 * (Fintype.card k : ℝ) * (∑ i, normalizedEnergy U (Q i)) := by ring
    _ ≤ 8 * (Fintype.card k : ℝ) * (4 * (∑ i, normalizedEnergy U (V i))) := ht'
    _ = _ := by ring


end Papers.LowTotalDegree.BCSHalting.ALTGreedyReducing
