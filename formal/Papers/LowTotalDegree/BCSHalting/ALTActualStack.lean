module

public import Papers.LowTotalDegree.BCSHalting.ALTStackedPartition
public import Papers.LowTotalDegree.BCSHalting.ALTRectEnergy
public import Papers.LowTotalDegree.BCSHalting.PolarCornerBothSides
import Mathlib.Tactic

/-! Actual stacked range operator, block-reducing corner units, and both
directional energy estimates used in ALT Proposition 3.5. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualStack

open Matrix Round ALTStackedFamily ALTStackedPartition ALTPartitionStretch
open ALTRectEnergy ALTTheorem34 ALTMatrixCoarea ALTNormalizedCoarea
open CornerWordTransport PolarCornerBothSides
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {h j l : Type} [Fintype h] [DecidableEq h] [Fintype j] [DecidableEq j] [Fintype l]

local notation "H" => Matrix h h ℂ

def cornerCoordinates {r : ℕ} {q : H} (W : Matrix h (Fin r) ℂ)
    (hW : Wᴴ * W = 1) (hQ : W * Wᴴ = q) (V : CornerUnitary q) :
    unitary (Matrix (Fin r) (Fin r) ℂ) := by
  refine ⟨Wᴴ * V.val * W, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (Wᴴ * V.val * W)ᴴ * (Wᴴ * V.val * W) = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = Wᴴ * V.valᴴ * (W * Wᴴ) * V.val * W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * (V.valᴴ * (q * V.val)) * W := by rw [hQ]; simp only [Matrix.mul_assoc]
    _ = Wᴴ * (q * W) := by rw [V.left, V.gram, Matrix.mul_assoc]
    _ = 1 := by rw [← hQ, Matrix.mul_assoc, hW, Matrix.mul_one, hW]

omit [DecidableEq h] in
theorem cornerCoordinates_right {r : ℕ} {q : H} (W : Matrix h (Fin r) ℂ)
    (hW : Wᴴ * W = 1) (hQ : W * Wᴴ = q) (V : CornerUnitary q) :
    W * (cornerCoordinates W hW hQ V : Matrix (Fin r) (Fin r) ℂ) = V.val * W := by
  change W * (Wᴴ * V.val * W) = V.val * W
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, V.left]

omit [DecidableEq h] in
theorem cornerCoordinates_left {r : ℕ} {q : H} (W : Matrix h (Fin r) ℂ)
    (hW : Wᴴ * W = 1) (hQ : W * Wᴴ = q) (V : CornerUnitary q) :
    (cornerCoordinates W hW hQ V : Matrix (Fin r) (Fin r) ℂ) * Wᴴ = Wᴴ * V.val := by
  change Wᴴ * V.val * W * Wᴴ = Wᴴ * V.val
  rw [Matrix.mul_assoc (Wᴴ * V.val), hQ, Matrix.mul_assoc, V.right]

structure ActualStack (U : l → unitary H) (q : j → H) where
  rank : j → ℕ
  frames : ∀ i, Matrix h (Fin (rank i)) ℂ
  frame : ∀ i, (frames i)ᴴ * frames i = 1 ∧ frames i * (frames i)ᴴ = q i
  dim_le : Fintype.card (Σ i, Fin (rank i)) ≤ 3 * Fintype.card h
  units : l → unitary (Matrix (Σ i, Fin (rank i)) (Σ i, Fin (rank i)) ℂ)
  reducing : ∀ l i, (units l : Matrix (Σ i, Fin (rank i)) (Σ i, Fin (rank i)) ℂ) * slot i =
    slot i * (units l : Matrix (Σ i, Fin (rank i)) (Σ i, Fin (rank i)) ℂ)
  row_error :
    intertwining U units (columnStack frames)ᴴ ≤ ∑ i, normalizedEnergy U (q i)
  column_error : ∀ (l : l) (i : j),
    ‖(U l : H) * (frames i * selector (r := rank) i) -
      (frames i * selector (r := rank) i) *
        (units l : Matrix (Σ i, Fin (rank i)) (Σ i, Fin (rank i)) ℂ)‖ ^ 2 ≤
      ‖(U l : H) * q i - q i * (U l : H)‖ ^ 2

theorem exists_actual_stack [Nonempty h] (U : l → unitary H) (q : j → H)
    (hq : ∀ i, IsProj (q i)) (hTrace : (∑ i, normalizedTrace (q i)) ≤ 3) :
    Nonempty (ActualStack U q) := by
  obtain ⟨r, W, hW, hd, _⟩ := exists_column_stack q hq hTrace
  let m := Σ i, Fin (r i)
  let F : Matrix m h ℂ := (columnStack W)ᴴ
  have hV (l : l) (i : j) : ∃ C : CornerUnitary (q i),
      ‖(U l : H) * q i - C.val‖ ^ 2 ≤ ‖(U l : H) * q i - q i * (U l : H)‖ ^ 2 ∧
      ‖q i * (U l : H) - C.val‖ ^ 2 ≤ ‖(U l : H) * q i - q i * (U l : H)‖ ^ 2 :=
    exists_both_errors (U l) (q i) (hq i).1 (hq i).2
  choose C hC using hV
  let D (l : l) (i : j) := cornerCoordinates (W i) (hW i).1 (hW i).2 (C l i)
  let V (l : l) := blockUnitary (D l)
  have hSpan (i : j) : q i * W i = W i := by
    rw [← (hW i).2, Matrix.mul_assoc, (hW i).1, Matrix.mul_one]
  have hSpan' (i : j) : (W i)ᴴ * q i = (W i)ᴴ := by
    rw [← (hW i).2, ← Matrix.mul_assoc, (hW i).1, Matrix.one_mul]
  refine ⟨⟨r, W, hW, hd, V, fun l i => (slot_commutes _ i).symm, ?_, ?_⟩⟩
  · have hSqEntries {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℂ) :
        ‖X‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (X i j) := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
      · simp only [Real.rpow_two, Complex.sq_norm]
      · positivity
    have hRows (X : Matrix (Σ i, Fin (r i)) h ℂ) :
        (∑ i, ‖selector (r := r) i * X‖ ^ 2) = ‖X‖ ^ 2 := calc
      _ = ∑ i, ∑ a : Fin (r i), ∑ b : h, Complex.normSq (X ⟨i, a⟩ b) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [selector_row, hSqEntries, Matrix.of_apply]
      _ = _ := by rw [hSqEntries, Fintype.sum_sigma]
    have hEach (l : l) :
        ‖(V l : Matrix m m ℂ) * F - F * (U l : H)‖ ^ 2 ≤
          ∑ i, ‖(U l : H) * q i - q i * (U l : H)‖ ^ 2 := by
      rw [← hRows ((V l : Matrix m m ℂ) * F - F * (U l : H))]
      apply Finset.sum_le_sum
      intro i _
      have hE : selector i * ((V l : Matrix m m ℂ) * F - F * (U l : H)) =
          (W i)ᴴ * ((C l i).val - q i * (U l : H)) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, selector_block,
          Matrix.mul_assoc, selector_stack, cornerCoordinates_left, Matrix.mul_sub,
          ← Matrix.mul_assoc, hSpan']
      rw [hE]
      have hs : (1 - ((W i)ᴴ)ᴴ * (W i)ᴴ).PosSemidef := by
        rw [Matrix.conjTranspose_conjTranspose, (hW i).2]
        exact (hq i).one_sub.posSemidef
      exact (rect_left_mul_sq_le _ _ hs).trans (by rw [norm_sub_rev]; exact (hC l i).2)
    have hh := Finset.sum_le_sum (s := Finset.univ) fun l _ => hEach l
    have hBound := div_le_div_of_nonneg_right hh
      (by positivity : 0 ≤ (4 : ℝ) * Fintype.card l * Fintype.card h)
    unfold intertwining normalizedEnergy energy denom
    rw [← Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset j))]
    exact hBound
  · intro l i
    let J : Matrix h m ℂ := W i * selector i
    have hJJ : J * Jᴴ = q i := by
      unfold J
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (selector i),
        selector_mul_star, Matrix.one_mul, (hW i).2]
    have hJV : J * (V l : Matrix m m ℂ) = (C l i).val * J := by
      unfold J
      rw [Matrix.mul_assoc, selector_block, ← Matrix.mul_assoc, cornerCoordinates_right,
        Matrix.mul_assoc]
    have hh : (U l : H) * J - J * (V l : Matrix m m ℂ) =
        ((U l : H) * q i - (C l i).val) * J := by
      rw [hJV, Matrix.sub_mul, Matrix.mul_assoc (U l : H)]
      unfold J
      rw [← Matrix.mul_assoc (q i), hSpan]
    change ‖(U l : H) * J - J * (V l : Matrix m m ℂ)‖ ^ 2 ≤ _
    rw [hh]
    have hp : (1 - J * Jᴴ).PosSemidef := by rw [hJJ]; exact (hq i).one_sub.posSemidef
    exact (rect_right_mul_sq_le _ _ hp).trans (hC l i).1

end Papers.LowTotalDegree.BCSHalting.ALTActualStack
