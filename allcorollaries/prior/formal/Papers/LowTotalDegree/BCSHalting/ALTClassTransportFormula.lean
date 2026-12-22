module
public import Papers.LowTotalDegree.BCSHalting.ALTClassMatrixUnits
import Mathlib.Tactic

/-! Transporting the standard rank-class algebra takes the exact
orthogonal sum of its physically reconstructed matrix factors. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassTransportFormula

open Matrix Finset ALTAssemblyFrames ALTClassFrames CenterBlockTwirl ALTClassMatrixUnits
open scoped BigOperators Kronecker
variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
variable (n r : C → ℕ)
local notation "D" c => (Fin (n c) × Fin (r c))
local notation "B" c => Matrix (Fin (n c)) (Fin (n c)) ℂ
local notation "I" => (Σ c, D c)

omit [Fintype d] [DecidableEq d] in
theorem embed_transport_formula
    (V : ∀ c, Matrix d (D c) ℂ) (X : ∀ c, B c) :
    assemble (fun c => D c) V * embed n r X * (assemble (fun c => D c) V)ᴴ =
      ∑ c, V c * amplify (R := Fin (r c)) (X c) * (V c)ᴴ := by
  ext a b
  let W := assemble (fun c => D c) V
  change ∑ j : I, (W * embed n r X) a j * star (V j.1 b j.2) = _
  have h (c : C) (v : D c) :
      (W * embed n r X) a ⟨c, v⟩ = (V c * amplify (R := Fin (r c)) (X c)) a v := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single c]
    · simp only [embed_apply, blockDiagonal'_apply_eq, Matrix.mul_apply]
      rfl
    · intro y _ hy
      apply sum_eq_zero
      intro z _
      rw [embed_apply, blockDiagonal'_apply_ne _ _ _ hy, mul_zero]
    · simp
  rw [Fintype.sum_sigma, Matrix.sum_apply]
  refine sum_congr rfl fun c _ => ?_
  simp only [h, Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [Fintype d] [DecidableEq d] in
theorem physical_units_formula
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (X : ∀ c, B c) :
    frame n r V * embed n r X * (frame n r V)ᴴ =
      ∑ c, ∑ i, ∑ j, X c i j • units n r V c i j := by
  rw [frame, embed_transport_formula]
  exact sum_congr rfl fun c _ => class_entry n r V c (X c)

end Papers.LowTotalDegree.BCSHalting.ALTClassTransportFormula
