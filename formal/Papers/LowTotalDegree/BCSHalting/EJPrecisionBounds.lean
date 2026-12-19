module

public import Papers.LowTotalDegree.BCSHalting.EJPOneDisplacement
public import Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCompiler
import Mathlib.Tactic

/-! Effective squared-energy bounds for the three actual alphabets in the
§6 compiler, obtained by explicit rational majorants of the exact spectral
displacement estimates. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.EJPrecisionBounds

open EJKazhdanScalars MatrixBlockKazhdanConstants MatrixMachineWitness
open MatrixSOSKazhdanInputs MatrixRationalSOSSearch MatrixRationalSOSCandidate MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionTransvectionLists
open HaltingGroupWitness (Word)
open PrimitiveGaussianCodes (RatCode ofRat ratValue ratValue_ofRat)
open scoped BigOperators

/-- An integer majorant for the all-elements diagonal displacement factor. -/
def diagonalMajorant (d : ℕ) : ℕ := 1344 + 64 * d

/-- An integer majorant for the one-root displacement obtained by transport. -/
def elementaryMajorant (d : ℕ) : ℕ := 2 + 2 * diagonalMajorant d

theorem diagonal_le_majorant (d : ℕ) (hd : 1 ≤ d) :
    2 / diagonalConstant d ≤ (diagonalMajorant d : ℝ) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : Real.sqrt 6 ≤ (5 / 2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hb : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hc : Real.sqrt (3 * (d : ℝ)) ≤ 2 * d := by
    rw [Real.sqrt_le_left (by positivity)]
    have hm : 0 ≤ (d : ℝ) * (4 * d - 3) :=
      mul_nonneg (by positivity) (by linarith only [hD])
    nlinarith only [hm]
  rw [diagonalConstant, div_div_eq_mul_div]
  simp only [div_one, diagonalMajorant, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  unfold relativeFactor
  linarith only [ha, hb, hc]

theorem elementary_le_majorant (d : ℕ) (hd : 1 ≤ d) :
    elementaryConstant (diagonalConstant d) ≤ (elementaryMajorant d : ℝ) := by
  have h := diagonal_le_majorant d hd
  simp only [elementaryConstant, elementaryMajorant, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_div_assoc]
  linarith only [h]

/-- The main top group at machine index `n + 1` has top rank `n + 4`. -/
def pFactor (n : ℕ) : ℕ := diagonalMajorant (n + 4)

/-- The parabolic has complementary rank `n + 3`. -/
def pOneFactor (n : ℕ) : ℕ := diagonalMajorant (n + 3) + (n + 3) * elementaryMajorant (n + 3)

/-- The middle diagonal of H has rank four; the top block has rank `n + 4`. -/
def hFactor (n : ℕ) : ℕ :=
  diagonalMajorant 4 + 4 * (n + 5) * elementaryMajorant 4 +
    2 * (n + 4) * (elementaryMajorant 4 + 1)

theorem p_le_factor (n : ℕ) : 2 / diagonalConstant ((n + 1) + 3) ≤ (pFactor n : ℝ) :=
  diagonal_le_majorant (n + 4) (by omega)

theorem pOne_le_factor (n : ℕ) :
    2 / diagonalConstant (n + 3) + (n + 3 : ℕ) * elementaryConstant (diagonalConstant (n + 3)) ≤
      (pOneFactor n : ℝ) := by
  simp only [pOneFactor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact add_le_add (diagonal_le_majorant _ (by omega))
    (mul_le_mul_of_nonneg_left (elementary_le_majorant _ (by omega)) (by positivity))

theorem h_le_factor (n : ℕ) :
    2 / diagonalConstant 4 +
      4 * (↑((n + 1) + 3 : ℕ) + 1) * elementaryConstant (diagonalConstant 4) +
      2 * ↑((n + 1) + 3 : ℕ) * (elementaryConstant (diagonalConstant 4) + 1) ≤ (hFactor n : ℝ) := by
  have he := elementary_le_majorant 4 (by omega)
  simp only [hFactor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [show (n : ℝ) + 1 + 3 = (n : ℝ) + 4 by ring,
    show (n : ℝ) + 4 + 1 = (n : ℝ) + 5 by ring]
  exact add_le_add
    (add_le_add (diagonal_le_majorant 4 (by omega))
      (mul_le_mul_of_nonneg_left he (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity))

/-- A squared natural factor encoded as a genuine rational search coefficient. -/
def squareCode (B : ℕ) : RatCode := ofRat ((B : ℚ) ^ 2)

theorem squareCode_pos {B : ℕ} (hB : 0 < B) : 0 < ratValue (squareCode B) := by
  rw [squareCode, ratValue_ofRat]
  positivity

/-- A pointwise linear displacement estimate on all group elements gives the
SOS squared-energy bound for exactly the supplied finite generator list. -/
theorem displacement_of_uniform {I : Type} (n : ℕ) (label : I → Letter n)
    (S : List (Word I)) (hS : ∀ s : I, [(s, false)] ∈ S) (B : ℕ)
    (hUniform : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
      ∀ (π : group n label →* K ≃ₗᵢ[ℂ] K) (v : K) (δ : ℝ), 0 ≤ δ →
        (∀ s : I, ‖π (denote n label [(s, false)]) v - v‖ ≤ δ) →
        ∀ g : group n label, ‖π g v - v‖ ≤ (B : ℝ) * δ)
    (w : Word I) : DisplacementBound n label S w (squareCode B) := by
  intro K _ _ _ π v
  let E := ∑ j : Fin S.length, ‖π (denote n label (S.get j)) v - v‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGen (s : I) : ‖π (denote n label [(s, false)]) v - v‖ ≤ Real.sqrt E := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hS s)
    rw [← hj]
    exact (Real.le_sqrt (norm_nonneg _) hE).mpr
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖π (denote n label (S.get j)) v - v‖)
        (Finset.mem_univ j))
  have hDisp := hUniform K π v (Real.sqrt E) (Real.sqrt_nonneg E) hGen (denote n label w)
  calc
    ‖π (denote n label w) v - v‖ ^ 2 ≤ ((B : ℝ) * Real.sqrt E) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hDisp 2
    _ = (ratValue (squareCode B) : ℝ) * E := by
      rw [squareCode, ratValue_ofRat, Rat.cast_pow, Rat.cast_natCast, mul_pow, Real.sq_sqrt hE]

theorem p_sos (n : ℕ) (w : Word (PLetter (n + 1))) :
    DisplacementBound (n + 1) (pLabel (n + 1)) (generators (n + 1)) w (squareCode (pFactor n)) := by
  apply displacement_of_uniform _ _ _ (fun s =>
    List.mem_map.mpr ⟨s, Encodable.mem_sortedUniv s, rfl⟩)
  intro K _ _ _ π v δ hδ hGen g
  exact (EJMachineDisplacement.p_uniform (n + 1) π v δ hGen g).trans
    (mul_le_mul_of_nonneg_right (p_le_factor n) hδ)

theorem pOne_sos (n : ℕ) (w : Word (POneLetter (n + 1))) :
    DisplacementBound (n + 1) (pOneLabel (n + 1)) (pOneGenerators (n + 1)) w
      (squareCode (pOneFactor n)) := by
  apply displacement_of_uniform _ _ _ (fun s =>
    List.mem_map.mpr ⟨s, Encodable.mem_sortedUniv s, rfl⟩)
  intro K _ _ _ π v δ hδ hGen g
  exact (EJPOneDisplacement.pOne_uniform n π v δ hGen g).trans
    (mul_le_mul_of_nonneg_right (pOne_le_factor n) hδ)

theorem h_sos (n : ℕ) (w : Word (HLetter (n + 1))) :
    DisplacementBound (n + 1) (hLabel (n + 1)) (hGenerators (n + 1)) w
      (squareCode (hFactor n)) := by
  apply displacement_of_uniform _ _ _ (fun s =>
    List.mem_map.mpr ⟨s, Encodable.mem_sortedUniv s, rfl⟩)
  intro K _ _ _ π v δ hδ hGen g
  exact (EJMachineDisplacement.h_uniform (n + 1) π v δ hGen g).trans
    (mul_le_mul_of_nonneg_right (h_le_factor n) hδ)

/-- The exact compiler needs no externally supplied spectral hypotheses. -/
def bounds (n : ℕ) : Bounds n where
  Cₚ := squareCode (pFactor n)
  Cₚ₁ := squareCode (pOneFactor n)
  Cₕ := squareCode (hFactor n)
  p := p_sos n
  pOne := pOne_sos n
  h := h_sos n

theorem bounds_positive (n : ℕ) :
    0 < ratValue (bounds n).Cₚ ∧ 0 < ratValue (bounds n).Cₚ₁ ∧ 0 < ratValue (bounds n).Cₕ := by
  refine ⟨squareCode_pos ?_, squareCode_pos ?_, squareCode_pos ?_⟩
  · unfold pFactor diagonalMajorant
    positivity
  · unfold pOneFactor diagonalMajorant
    positivity
  · unfold hFactor diagonalMajorant
    positivity

end Papers.LowTotalDegree.BCSHalting.EJPrecisionBounds
