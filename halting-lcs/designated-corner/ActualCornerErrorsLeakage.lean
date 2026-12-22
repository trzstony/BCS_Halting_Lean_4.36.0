import CornerDetectingComparison
import BinaryCanonicalLaw
import Papers.LowTotalDegree.BCSHalting.CVYFullCornerPolar
import Papers.LowTotalDegree.BCSHalting.EffectiveConjugationError

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder
set_option maxHeartbeats 350000

/-! Step 6's upgrade from the tested degree-eight products to uniform
projection boundary on the entire degree-sixteen coefficient family. -/
namespace HaltingLCS.ActualCornerErrors

open Matrix Finset
open Papers.LowTotalDegree.Dilation
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DetectingSupport
open HaltingLCSCornerBoundary BaseRestrictionGap SlofstraSixRows

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

private theorem hs_norm_actual (A : M) : ‖hs A‖ = ‖A‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (BaseCutIsometry.hs_sq_eq_frob_sq A)

private theorem complement_left_contract (e A : M) (hE : e.IsHermitian) (hee : e * e = e) :
    ‖(1 - e) * A‖ ≤ ‖A‖ := by
  apply EffectiveConjugationError.left_contraction
  have h : (1 - e)ᴴ = 1 - e := by simp [hE.eq]
  rw [h]
  rw [show 1 - (1 - e) * (1 - e) = e by
    have he0 : (1 - e) * e = 0 := by
      rw [Matrix.sub_mul, one_mul, hee, sub_self]
    rw [Matrix.mul_sub, Matrix.mul_one, he0, sub_zero, sub_sub_cancel]]
  have hp := Matrix.posSemidef_conjTranspose_mul_self e
  rwa [hE.eq, hee] at hp

/-- In a genuine projection corner, changing a unitary in the column
norm controls its squared boundary without a lower bound on the rank. -/
theorem boundary_squared_perturbation (e : M) (he : e ≠ 0)
    (hE : e.IsHermitian) (hee : e * e = e) (U₀ V₀ : U n) :
    boundary e ‖e‖ V₀ ^ 2 ≤
      2 * boundary e ‖e‖ U₀ ^ 2 + 4 * atCorner e ((V₀ : M) - U₀) ‖e‖ ^ 2 := by
  let a := ‖(1 - e) * (U₀ : M) * e‖
  let b := ‖((V₀ : M) - U₀) * e‖
  have hsplit : (1 - e) * (V₀ : M) * e =
      (1 - e) * (U₀ : M) * e + (1 - e) * (((V₀ : M) - U₀) * e) := by noncomm_ring
  have h : ‖(1 - e) * (V₀ : M) * e‖ ≤ a + b := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (complement_left_contract e _ hE hee))
  have hpow : ‖(1 - e) * (V₀ : M) * e‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [hh, sq_nonneg (a - b)]
  let c := ‖(1 - e) * (V₀ : M) * e‖
  let d := ‖e‖ ^ 2
  have hd : 0 < d := pow_pos (norm_pos_iff.mpr he) _
  have conv (W : U n) :
      boundary e ‖e‖ W ^ 2 = 2 * ‖(1 - e) * (W : M) * e‖ ^ 2 / d := by
    unfold boundary
    rw [div_pow, CVYFullCornerPolar.comm_sq_eq_two_leakage W e hE hee]
  have ha : boundary e ‖e‖ U₀ ^ 2 = 2 * a ^ 2 / d := conv U₀
  have hc : boundary e ‖e‖ V₀ ^ 2 = 2 * c ^ 2 / d := conv V₀
  have hb : atCorner e ((V₀ : M) - U₀) ‖e‖ ^ 2 = b ^ 2 / d := by
    exact div_pow _ _ _
  rw [ha, hb, hc]
  calc
    _ ≤ (2 * (2 * a ^ 2 + 2 * b ^ 2)) / d :=
      (div_le_div_iff_of_pos_right hd).mpr (mul_le_mul_of_nonneg_left hpow (by norm_num))
    _ = _ := by ring

section Detection

variable {V Ω : Type*} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype Ω]

/-- Pointwise-to-detecting-mean boundary for exact additive unitaries.
It uses the conjugation orbit of the projection itself. -/
theorem additive_detecting_boundary {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) {p : ℝ} (hp : 0 < p) (hd : Detecting p s)
    (e : M) (F : V → U n) (hU : ∀ x y, F (x + y) = F x * F y) (a : V) :
    boundary e ‖e‖ (F a) ^ 2 ≤ p⁻¹ * (𝔼 z : Ω, boundary e ‖e‖ (F (s z)) ^ 2) := by
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (n × n)) :=
    InnerProductSpace.rclikeToReal ℂ _
  let f (x : V) := (‖e‖⁻¹ : ℝ) • hs ((F x : M) * e * ((F x)⁻¹ : U n).val)
  have hf (x a : V) : ‖f (x + a) - f x‖ = boundary e ‖e‖ (F a) := by
    let X : M := F x
    let Y : M := F a
    let XX : M := ((F x)⁻¹ : U n)
    let YY : M := ((F a)⁻¹ : U n)
    have hco : (F (x + a) : M) * e * ((F (x + a))⁻¹ : U n).val - X * e * XX =
        X * (Y * e * YY - e) * XX := by
      rw [hU, _root_.mul_inv_rev]
      change (X * Y) * e * (YY * XX) - X * e * XX = _
      noncomm_ring
    change ‖(‖e‖⁻¹ : ℝ) • hs ((F (x + a) : M) * e * ((F (x + a))⁻¹ : U n).val) -
      (‖e‖⁻¹ : ℝ) • hs (X * e * XX)‖ = _
    rw [← smul_sub, ← hs_sub, hco, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hs_norm_actual]
    have hYY : Y * YY = 1 := by
      simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
        congrArg Subtype.val (mul_inv_cancel (F a))
    have mid : Y * e * YY - e = (Y * e - e * Y) * YY := by
      rw [Matrix.sub_mul, Matrix.mul_assoc e Y YY, hYY, Matrix.mul_one]
    change ‖e‖⁻¹ * ‖(F x : M) * (Y * e * YY - e) * ((F x)⁻¹ : U n).val‖ = _
    rw [frobenius_mul_unitary, frobenius_unitary_mul, mid]
    change ‖e‖⁻¹ * ‖(Y * e - e * Y) * ((F a)⁻¹ : U n).val‖ = _
    rw [frobenius_mul_unitary]
    simp only [boundary, div_eq_mul_inv, mul_comm, Y]
  simpa only [hf, Fintype.expect_const] using hilbert_shift_detecting_basis b s p hp hd f a

end Detection

section ProductBound

variable {A V Ω : Type*} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype Ω] [Nonempty Ω]

def localComm (X Y : U n) : U n := X * Y * X⁻¹ * Y⁻¹

theorem localComm_boundary (e : M) (he : e ≠ 0) (X Y : U n)
    (α : ℝ) (hX : boundary e ‖e‖ X ≤ α) (hY : boundary e ‖e‖ Y ≤ α) :
    boundary e ‖e‖ (localComm X Y) ≤ 4 * α := by
  have hp := norm_pos_iff.mpr he
  have h₁ := boundary_mul e hp X Y
  have h₂ := boundary_mul e hp (X * Y) X⁻¹
  have h₃ := boundary_mul e hp (X * Y * X⁻¹) Y⁻¹
  rw [boundary_inv] at h₂ h₃
  change boundary e ‖e‖ (X * Y * X⁻¹ * Y⁻¹) ≤ _
  linarith only [hX, hY, h₁, h₂, h₃]

/-- Use the actual two sampled factors as the comparison's two inputs;
only the side-difference mean in the chosen corner is needed. -/
theorem product_detecting_boundary {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → A) (m : A → A → V) (hdet : Detecting (1/16) (fun z : Ω × Ω => m (s z.1) (s z.2)))
    (e : M) (he : e ≠ 0) (hE : e.IsHermitian) (hee : e * e = e)
    (X Y : A → U n) (Z : V → U n) (hZ : ∀ x y, Z (x + y) = Z x * Z y)
    {α μ : ℝ} (_hα : 0 ≤ α)
    (hX : ∀ a, boundary e ‖e‖ (X a) ≤ α) (hY : ∀ a, boundary e ‖e‖ (Y a) ≤ α)
    (hμ : (𝔼 z : Ω × Ω, atCorner e ((Z (m (s z.1) (s z.2)) : M) -
      (localComm (X (s z.1)) (Y (s z.2)) : M)) ‖e‖ ^ 2) ≤ μ)
    (a : V) : boundary e ‖e‖ (Z a) ^ 2 ≤ 512 * α ^ 2 + 64 * μ := by
  let f (z : Ω × Ω) := atCorner e ((Z (m (s z.1) (s z.2)) : M) -
      (localComm (X (s z.1)) (Y (s z.2)) : M)) ‖e‖
  have hterm (z : Ω × Ω) : boundary e ‖e‖ (Z (m (s z.1) (s z.2))) ^ 2 ≤
      32 * α ^ 2 + 4 * f z ^ 2 := by
    have h := boundary_squared_perturbation e he hE hee
      (localComm (X (s z.1)) (Y (s z.2))) (Z (m (s z.1) (s z.2)))
    have hb := localComm_boundary e he (X (s z.1)) (Y (s z.2)) α (hX _) (hY _)
    have hs := pow_le_pow_left₀ (boundary_nonneg e (norm_nonneg _) _) hb 2
    change _ ≤ _ + 4 * f z ^ 2 at h
    nlinarith only [h, hs]
  have hmean : (𝔼 z : Ω × Ω, boundary e ‖e‖ (Z (m (s z.1) (s z.2))) ^ 2) ≤
      32 * α ^ 2 + 4 * μ := by
    calc
      _ ≤ (𝔼 z : Ω × Ω, (32 * α ^ 2 + 4 * f z ^ 2)) :=
        Finset.expect_le_expect fun z _ => hterm z
      _ = 32 * α ^ 2 + 4 * (𝔼 z : Ω × Ω, f z ^ 2) := by
        rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.mul_expect]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ 4 by norm_num))
  have hu := additive_detecting_boundary b (fun z : Ω × Ω => m (s z.1) (s z.2))
    (by norm_num : 0 < (1/16 : ℝ)) hdet e Z hZ a
  norm_num at hu
  linarith only [hu, hmean]

end ProductBound

end
end HaltingLCS.ActualCornerErrors
