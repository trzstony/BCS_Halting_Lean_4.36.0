module

public import Papers.LowTotalDegree.BCSHalting.ALTGlobalCornerEdit
public import Papers.LowTotalDegree.BCSHalting.ALTRankOneRefinement
import Mathlib.Tactic

/-! The finite coordinate conclusion of ALT Theorem 4.3. The partner
tuple stays close to the original, and exceptional corners are split
into rank-one literal projections without changing that tuple. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTFiniteExpandingPartition

open Matrix Round ALTNormalizedCoarea ALTGreedyCorrection ALTGreedyReducing
open ALTAlmostExpanding ALTPeelAggregate ALTActualCornerGaps ALTGlobalCornerEdit
open ALTGlobalCornerUnits ALTRankOneRefinement ALTLowTransport ALTRectEnergy
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty d] [Nonempty k]
local notation "M" => Matrix d d ℂ

structure ExpandingPartition (U : k → unitary M) (gap edit : ℝ) where
  kept : ℕ
  discarded : ℕ
  block : Fin kept ⊕ Fin discarded → M
  block_projection : ∀ i, IsProj (block i)
  block_orthogonal : ∀ i j, i ≠ j → block i * block j = 0
  block_sum : (∑ i, block i) = 1
  units : k × Bool → unitary M
  reduce : ∀ j i, (units j : M) * block i = block i * (units j : M)
  near : (∑ j : k × Bool, ‖(U j.1 : M) - (units j : M)‖ ^ 2 / Fintype.card d) ≤ edit
  scalar_gap : ∀ i, block i ≠ 0 → ∀ X : M, block i * X = X → X * block i = X →
    gap * (‖X - (X.trace / (block i).rank) • block i‖ ^ 2 / Fintype.card d) ≤
      normalizedEnergy units X

def defectBound (κ η : ℝ) : ℝ := 86400 * η ^ 2 + 6 * (κ / 512)⁻¹ ^ 2 * η

def coordinateEdit (κ η h : ℝ) : ℝ :=
  4 * (38400 * h * η ^ 2) + 2 * h * defectBound κ η +
    16 * h * (12 * η + 16 * defectBound κ η / (κ / 1024))

omit [Nonempty k] in
theorem doubled_edit_triangle (U W : k → unitary M) (V : k × Bool → unitary M) :
    (∑ j : k × Bool, ‖(U j.1 : M) - (V j : M)‖ ^ 2 / Fintype.card d) ≤
      4 * (∑ j, ‖(U j : M) - (W j : M)‖ ^ 2 / Fintype.card d) +
        2 * (∑ j : k × Bool, ‖(W j.1 : M) - (V j : M)‖ ^ 2 / Fintype.card d) := by
  let A (j : k) := ‖(U j : M) - (W j : M)‖ ^ 2
  let B (j : k × Bool) := ‖(W j.1 : M) - (V j : M)‖ ^ 2
  have hp (j : k × Bool) :
      ‖(U j.1 : M) - (V j : M)‖ ^ 2 ≤ 2 * A j.1 + 2 * B j := by
    rw [show (U j.1 : M) - (V j : M) =
      ((U j.1 : M) - (W j.1 : M)) + ((W j.1 : M) - (V j : M)) by abel]
    have h := norm_add_sq ((U j.1 : M) - (W j.1 : M)) ((W j.1 : M) - (V j : M))
    change _ ≤ 2 * (A j.1 + B j) at h
    linarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hA : (∑ j : k × Bool, A j.1) = 2 * (∑ j, A j) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum]
  rw [hA] at h
  have hd : 0 ≤ (Fintype.card d : ℝ) := by positivity
  simp only [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right h hd).trans_eq ?_
  change (2 * (2 * ∑ i, A i) + 2 * ∑ i, B i) / Fintype.card d =
    4 * ((∑ i, A i) / Fintype.card d) + 2 * ((∑ i, B i) / Fintype.card d)
  ring

set_option maxHeartbeats 1400000 in
-- Transport the exact corner data through the dependent exceptional refinement.
theorem actual_finite_expanding_partition (U : k → unitary M) (R : M) (κ α η : ℝ) (m : ℕ)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (K : CorrectedFamily U R κ α η m) :
    Nonempty (ExpandingPartition U (κ ^ 2 / 2 ^ (28 : ℕ))
      (coordinateEdit κ η (Fintype.card k))) := by
  obtain ⟨W, ξ, Z, hNear, hξ, hZdata, hO, hEnergy, hT⟩ :=
    actual_corners_with_scalar_gap U R κ α η m hκ hκ' K
  have hZ (i : Fin m) := (hZdata i).1
  let G (i : Fin m) := Classical.choice (hZdata i).2.2
  let P := withComplement Z
  let V := filledUnits W κ Z hZ hO G
  let C := localFilled W κ Z hZ hO G
  obtain ⟨hP, hO', hS⟩ := complement_partition Z hZ hO
  let T : M := 1 - ∑ i, Z i
  have hVT (j : k × Bool) : (V j : M) * T = T ∧ T * (V j : M) = T := by
    exact ⟨assembled_right P (C j) hO' hS 0, assembled_left P (C j) hO' hS 0⟩
  obtain ⟨A, hA, hAO, hAS, hAV, hAG⟩ :=
    refined_identity_corner V T (hP 0) hVT (κ ^ 2 / 2 ^ (28 : ℕ))
  let Q : Fin m ⊕ Fin T.rank → M := Sum.elim Z A
  have hCross (i : Fin m) (j : Fin T.rank) : Z i * A j = 0 := by
    have ht : Z i * T = 0 := hO' i.succ 0 (by simp)
    have hap := support_left T (A j) (hP 0) (hA j).1 (hA j).2.1
    calc
      _ = Z i * (T * A j) := by rw [hap]
      _ = _ := by rw [← Matrix.mul_assoc, ht, Matrix.zero_mul]
  have hOrth (i j : Fin m ⊕ Fin T.rank) (hij : i ≠ j) : Q i * Q j = 0 := by
    rcases i with i | i <;> rcases j with j | j
    · exact hO i j (fun hh => hij (congrArg Sum.inl hh))
    · exact hCross i j
    · change A i * Z j = 0
      simpa only [Matrix.conjTranspose_mul, (hZ j).1, (hA i).1.1,
        Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose (hCross j i)
    · exact hAO i j (fun hh => hij (congrArg Sum.inr hh))
  have hReduce (j : k × Bool) (i : Fin m ⊕ Fin T.rank) :
      (V j : M) * Q i = Q i * (V j : M) := by
    rcases i with i | i
    · exact (assembled_right P (C j) hO' hS i.succ).trans
        (assembled_left P (C j) hO' hS i.succ).symm
    · exact (hAV j i).1.trans (hAV j i).2.symm
  refine ⟨⟨m, T.rank, Q, ?_, hOrth, ?_, V, hReduce, ?_, ?_⟩⟩
  · intro i
    rcases i with i | i
    · exact hZ i
    · exact (hA i).1
  · rw [Fintype.sum_sum_type]
    change (∑ i, Z i) + (∑ i, A i) = 1
    rw [hAS]
    unfold T
    abel
  · have hSecond := filled_edit_bound W κ Z hZ hO G
    have hQ1 := mul_le_mul_of_nonneg_left hEnergy
      (by positivity : 0 ≤ 8 * (Fintype.card k : ℝ))
    have hQ2 := mul_le_mul_of_nonneg_left hT
      (by positivity : 0 ≤ 8 * (Fintype.card k : ℝ))
    have hδ := mul_le_mul_of_nonneg_left hNear (by norm_num : 0 ≤ (4 : ℝ))
    have hTriangle := doubled_edit_triangle U W V
    have hComp := mul_le_mul_of_nonneg_left hSecond (by norm_num : 0 ≤ (2 : ℝ))
    have hξ' := mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ (Fintype.card k : ℝ))
    have hξ'' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hξ
      (by norm_num : 0 ≤ (16 : ℝ))) (by positivity : 0 ≤ κ / 1024)
    have hξ''' := mul_le_mul_of_nonneg_left hξ''
      (by positivity : 0 ≤ 8 * (Fintype.card k : ℝ))
    change (∑ j : k × Bool, ‖(U j.1 : M) - (V j : M)‖ ^ 2 / Fintype.card d) ≤ _
    unfold coordinateEdit defectBound
    linarith only [hTriangle, hδ, hComp, hQ1, hQ2, hξ', hξ''']
  · intro i hi X hLX hRX
    rcases i with i | i
    · have h := (G i).gap hi X hLX hRX
      have he := assembled_energy P C hO' hS i.succ X hLX hRX
      exact h.trans_eq he.symm
    · exact hAG i X hLX hRX

end Papers.LowTotalDegree.BCSHalting.ALTFiniteExpandingPartition
