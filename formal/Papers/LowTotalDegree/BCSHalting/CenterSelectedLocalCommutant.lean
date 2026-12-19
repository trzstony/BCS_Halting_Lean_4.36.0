module
public import Papers.LowTotalDegree.BCSHalting.CornerExpectationCoordinates
public import Papers.LowTotalDegree.BCSHalting.TracialLocalContractionGap
import Mathlib.Tactic

/-! Exact identification of the selected corner relative commutant
from the transported two-sided energy inequalities on that same corner. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterSelectedLocalCommutant

open Matrix Filter CoordinateCornerUnitary CornerBasisTransfer CornerCoordinateMatrix
open CornerWordTransport
open CornerCoefficientTestLift CornerExpectationCoordinates CenterRankExpectation
open CenterRankClassAlgebra
open TracialMatrixQuotient TracialLocalContractionGap ALTContractionLift ALTSignedMatrixFamily
open BlockDiagonalGap
open scoped Matrix.Norms.Frobenius ComplexOrder Topology BigOperators

variable {S I J : Type} [Fintype S] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {Q : Matrix I I ℂ} (B : CornerCoordinates Q)
local notation "N" => Matrix (Fin (rank B)) (Fin (rank B)) ℂ
local notation "M" => Matrix I I ℂ

def toLocalTest (X : N) (hX : Contraction X) :
    LocalContraction Q :=
  let W := of_contraction B X hX (opposite_contraction X hX)
  ⟨W.val, W.left, W.right, W.gram, W.cogram⟩

theorem toLocalTest_val (X : N) (hX : Contraction X) :
    (toLocalTest B X hX).val = up B X := rfl

theorem comm_energy_coords (v : S → CornerUnitary Q) (X : N) :
    (∑ s, (‖(cornerUnitary B (v s)).val * X - X * (cornerUnitary B (v s)).val‖ /
      Real.sqrt (rank B : ℝ)) ^ 2) =
      (∑ s, ‖(v s).val * up B X - up B X * (v s).val‖ ^ 2) / Q.trace.re := by
  have h (s : S) := coords_comm_norm B (up B X) (up_support B X).1 (up_support B X).2 (v s)
  simp_rw [coords_up B X, CornerLocalConjugation.comm] at h
  simp_rw [h, div_pow]
  rw [Finset.sum_div, Real.sq_sqrt]
  exact (Complex.nonneg_iff.mp (cut_positive B).trace_nonneg).1

variable (n r : J → ℕ) [∀ j, NeZero (r j)]
variable (e : Matrix (Σ j : J, Fin (n j) × Fin (r j))
  (Σ j : J, Fin (n j) × Fin (r j)) ℂ ≃⋆ₐ[ℂ] Matrix I I ℂ)
variable (hQ : Q ∈ rankAlgebra n r e)

include hQ in
omit [∀ j, NeZero (r j)] in
theorem residual_coords (X : N) :
    (‖X - cutExpectation B n r e X‖ / Real.sqrt (rank B : ℝ)) ^ 2 =
      ‖up B X - ambient n r e (up B X)‖ ^ 2 / Q.trace.re := by
  let Z := up B X - ambient n r e (up B X)
  have hL : Q * Z = Z := by
    dsimp [Z]
    rw [Matrix.mul_sub, (up_support B X).1, (expect_support B n r e hQ X).1]
  have hR : Z * Q = Z := by
    dsimp [Z]
    rw [Matrix.sub_mul, (up_support B X).2, (expect_support B n r e hQ X).2]
  have hn := coords_norm_sq B Z hL hR
  dsimp [Z] at hn
  simp only [coords_sub, coords_up, cut_apply, down_apply] at hn ⊢
  rwa [div_pow, Real.sq_sqrt (by positivity)]

section Sequence

variable {D J' : ℕ → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Fintype (J' i)] [∀ i, DecidableEq (J' i)]
variable (q₀ : ∀ i, Matrix (D i) (D i) ℂ)
variable (B₀ : ∀ i, CornerCoordinates (q₀ i))
variable (n₀ r₀ : ∀ i, J' i → ℕ) [∀ i j, NeZero (r₀ i j)]
variable (T₀ : ∀ i : ℕ, Matrix (Σ j : J' i, Fin (n₀ i j) × Fin (r₀ i j))
  (Σ j : J' i, Fin (n₀ i j) × Fin (r₀ i j)) ℂ ≃⋆ₐ[ℂ] Matrix (D i) (D i) ℂ)
variable (v : ∀ i, S → CornerUnitary (q₀ i))

abbrev dims (i : ℕ) := rank (B₀ i)

def gens (s : S) : BSeq (dims q₀ B₀) :=
  unitaryMatrix _ (fun i => cornerUnitary (B₀ i) (v i s))

set_option maxHeartbeats 1200000 in
-- The ranks and normalized traces index genuinely different matrix spaces.
theorem exact_relative_commutant
    (hQ₀ : ∀ i, q₀ i ∈ rankAlgebra (n₀ i) (r₀ i) (T₀ i))
    (l : Filter ℕ) (C : ℝ) (ρ : ℕ → ℝ) (hr : Tendsto ρ l (𝓝 0))
    (hnear : ∀ᶠ i in l, ∀ X : LocalContraction (q₀ i),
      ‖X.val - ambient (n₀ i) (r₀ i) (T₀ i) X.val‖ ^ 2 / (q₀ i).trace.re ≤
        C * ((∑ s, ‖(v i s).val * X.val - X.val * (v i s).val‖ ^ 2) / (q₀ i).trace.re) + ρ i)
    (hrev : ∀ᶠ i in l, ∀ X : LocalContraction (q₀ i),
      ambient (n₀ i) (r₀ i) (T₀ i) X.val = X.val →
      (∑ s, ‖(v i s).val * X.val - X.val * (v i s).val‖ ^ 2) / (q₀ i).trace.re ≤ ρ i)
    (x : RingQuotient (dims q₀ B₀) l) :
    (∀ s, Commute (q _ l (gens q₀ B₀ v s)) x) ↔
      ∃ A : BSeq (dims q₀ B₀),
        (∀ i, up (B₀ i) (A.val i) ∈ rankAlgebra (n₀ i) (r₀ i) (T₀ i)) ∧ q _ l A = x := by
  let d := dims q₀ B₀
  let E (i : ℕ) := cutExpectation (B₀ i) (n₀ i) (r₀ i) (T₀ i)
  have hE (i : ℕ) (X : TracialMatrixQuotient.M d i) : Contraction X → Contraction (E i X) :=
    cut_contraction (B₀ i) (n₀ i) (r₀ i) (T₀ i) (hQ₀ i) X
  have hIdem (i : ℕ) (X : TracialMatrixQuotient.M d i) : E i (E i X) = E i X :=
    cut_idem (B₀ i) (n₀ i) (r₀ i) (T₀ i) (hQ₀ i) X
  have hEq (i : ℕ) (X : TracialMatrixQuotient.M d i) :
      energy d (gens q₀ B₀ v) i X =
        (∑ s, ‖(v i s).val * up (B₀ i) X - up (B₀ i) X * (v i s).val‖ ^ 2) /
          (q₀ i).trace.re :=
    comm_energy_coords (B₀ i) (v i) X
  have hn : ∀ᶠ i in l, ∀ X : TracialMatrixQuotient.M d i, Contraction X →
      norm₂ d i (X - E i X) ^ 2 ≤ C * energy d (gens q₀ B₀ v) i X + ρ i := by
    filter_upwards [hnear] with i hi X hX
    rw [hEq]
    change (‖X - E i X‖ / Real.sqrt (rank (B₀ i) : ℝ)) ^ 2 ≤ _
    rw [residual_coords _ _ _ _ (hQ₀ i) X]
    exact hi (toLocalTest (B₀ i) X hX)
  have hv : ∀ᶠ i in l, ∀ X : TracialMatrixQuotient.M d i, Contraction X → E i X = X →
      energy d (gens q₀ B₀ v) i X ≤ ρ i := by
    filter_upwards [hrev] with i hi X hX hEX
    rw [hEq]
    apply hi (toLocalTest (B₀ i) X hX)
    exact ambient_fix _ _ _ _ ((cut_fix _ _ _ _ (hQ₀ i) X).1 hEX)
  have equivalence := commutant_of_contraction_gap d E hE l (gens q₀ B₀ v) hIdem C ρ hr hn hv x
  refine equivalence.trans ⟨?_, ?_⟩
  · rintro ⟨X, hX, he⟩
    exact ⟨X, fun i => (cut_fix (B₀ i) (n₀ i) (r₀ i) (T₀ i) (hQ₀ i) _).1 (hX i), he⟩
  · rintro ⟨X, hX, he⟩
    exact ⟨X, fun i => (cut_fix (B₀ i) (n₀ i) (r₀ i) (T₀ i) (hQ₀ i) _).2 (hX i), he⟩

end Sequence

end Papers.LowTotalDegree.BCSHalting.CenterSelectedLocalCommutant
