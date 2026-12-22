module

public import Papers.LowTotalDegree.BCSHalting.CenterDiagonalTwirl
public import Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing
import Mathlib.Tactic

/-! Signed cyclic coordinate shifts twirl a full finite matrix block
to its normalized trace times the identity. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterScalarTwirl
open Matrix Finset CenterCyclicDiagonal CenterDiagonalTwirl CenterSpectralContraction
open ALTMatrixSmoothing
open scoped BigOperators

variable {n : ℕ} [NeZero n]
local notation "D" => Matrix (Fin n) (Fin n) ℂ

abbrev Choice (n : ℕ) := Fin n × (Fin n → Bool)

def twist (z : Choice n) : unitary D :=
  permUnitary (shift z.1) * signUnitary z.2

omit [NeZero n] in
theorem comp_conjugate (U V : unitary D) (X : D) :
    conjugate (U * V) X = conjugate U (conjugate V X) := by
  simp [conjugate, Matrix.mul_assoc]

theorem scalar_twirl (X : D) :
    ((Fintype.card (Choice n) : ℝ)⁻¹) • ∑ z, conjugate (twist z) X =
      ((n : ℂ)⁻¹ * Matrix.trace X) • (1 : D) := by
  let S := (Fin n → Bool)
  have hcard : Fintype.card (Choice n) = n * Fintype.card S := by
    simp [Choice, S]
  have hscale : (Fintype.card (Choice n) : ℝ)⁻¹ =
      (n : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ := by
    rw [hcard, Nat.cast_mul, mul_inv]
  rw [hscale, Fintype.sum_prod_type, mul_smul]
  have hd : (Fintype.card S : ℝ)⁻¹ • ∑ z : Fin n, ∑ s : S, conjugate (twist (z, s)) X =
      ∑ z : Fin n, (Fintype.card S : ℝ)⁻¹ • ∑ s : S, conjugate (twist (z, s)) X := smul_sum
  rw [hd]
  have hShift (z : Fin n) :
      (Fintype.card S : ℝ)⁻¹ • ∑ s : S, conjugate (twist (z, s)) X =
        conjugate (permUnitary (shift z)) (diagonal fun i => X i i) := by
    let T := (conjMap (permUnitary (shift z))).restrictScalars ℝ
    simp only [twist, comp_conjugate]
    change (Fintype.card S : ℝ)⁻¹ • ∑ s : S, T (conjugate (signUnitary s) X) =
      T (diagonal fun i => X i i)
    rw [← map_sum, ← map_smul, sign_twirl]
  simp_rw [hShift]
  have hc : (((n : ℝ)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  let A : D := ∑ z : Fin n, conjugate (permUnitary (shift z)) (diagonal fun i => X i i)
  change ((n : ℝ)⁻¹) • A = _
  calc
    _ = (RCLike.ofReal ((n : ℝ)⁻¹) : ℂ) • A := RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
    _ = ((n : ℂ)⁻¹) • A := congrArg (· • A) hc
    _ = _ := cyclic_diagonal_average (fun i => X i i)

end Papers.LowTotalDegree.BCSHalting.CenterScalarTwirl
