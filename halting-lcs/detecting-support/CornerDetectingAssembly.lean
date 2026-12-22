import CornerDetectingMultiplication
import CornerDetectingUnary
import BinaryCanonicalLaw

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.DetectingSupport

open Matrix
open Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
open Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

def cornerComm (e : Matrix n n ℂ) (X Y : U n) : ℝ :=
  atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Y * X : U n) : Matrix n n ℂ)) ‖e‖

def cornerMult (e : Matrix n n ℂ) (X Y Z : U n) : ℝ :=
  atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Z * Y * X : U n) : Matrix n n ℂ)) ‖e‖

variable {D E Ω Ξ : Type*} [Fintype D] [AddCommGroup D] [Module (ZMod 2) D]
  [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
  [Fintype Ω] [Nonempty Ω] [Fintype Ξ] [Nonempty Ξ]

set_option maxHeartbeats 2000000 in
/-- The manuscript's two-letter test on degree-eight inputs and
compatible commutation test on degree-sixteen inputs. The coefficient
inclusion and multiplication are used literally, and only a mean over
each of the two prescribed detecting laws is assumed. -/
theorem compatible_and_multiplication {d₁ d₂ : ℕ}
    (b₁ : Module.Basis (Fin d₁) (ZMod 2) D) (b₂ : Module.Basis (Fin d₂) (ZMod 2) E)
    (s : Ω → D) (t : Ξ → E) (hs : Detecting (1/4) s) (ht : Detecting (1/16) t)
    (i : D →ₗ[ZMod 2] E) (m : D →ₗ[ZMod 2] D →ₗ[ZMod 2] E)
    (e : Matrix n n ℂ) (he : e ≠ 0) (X Y Z : E → U n)
    (hX : ∀ x a, X (x + a) = X x * X a)
    (hY : ∀ x a, Y (x + a) = Y x * Y a)
    (hZ : ∀ x a, Z (x + a) = Z x * Z a)
    (α μC μM : ℝ) (hα : 0 ≤ α) (hμC : 0 ≤ μC)
    (hXB : ∀ x, boundary e ‖e‖ (X x) ≤ α)
    (hYB : ∀ x, boundary e ‖e‖ (Y x) ≤ α)
    (hZB : ∀ x, boundary e ‖e‖ (Z x) ≤ α)
    (hZX : (𝔼 z : Ξ, 𝔼 w : Ξ, cornerComm e (Z (t z)) (X (t w)) ^ 2) ≤ μC)
    (hZY : (𝔼 z : Ξ, 𝔼 w : Ξ, cornerComm e (Z (t z)) (Y (t w)) ^ 2) ≤ μC)
    (hM : (𝔼 z : Ω, 𝔼 w : Ω, cornerMult e (X (i (s z))) (Y (i (s w)))
        (Z (m (s z) (s w))) ^ 2) ≤ μM) :
    (∀ a b, cornerComm e (Z a) (X b) ^ 2 ≤ 256 * μC + 18496 * α) ∧
    (∀ a b, cornerComm e (Z a) (Y b) ^ 2 ≤ 256 * μC + 18496 * α) ∧
    ∀ a b, cornerMult e (X (i a)) (Y (i b)) (Z (m a b)) ^ 2 ≤
      16 * μM + 25 * (8 * Real.sqrt (256 * μC + 18496 * α) + 184 * α) := by
  have hComm (A : E → U n) (hA : ∀ x a, A (x + a) = A x * A a)
      (hAB : ∀ x, boundary e ‖e‖ (A x) ≤ α)
      (hMean : (𝔼 z : Ξ, 𝔼 w : Ξ, cornerComm e (Z (t z)) (A (t w)) ^ 2) ≤ μC)
      (a b : E) : cornerComm e (Z a) (A b) ^ 2 ≤ 256 * μC + 18496 * α := by
    have h := commutation_two_variables b₂ t (1/16) (by norm_num) ht e he Z A α 0
      hZB hAB (by intro x y; simp [hZ, atCorner]) (by intro x y; simp [hA, atCorner]) a b
    change cornerComm e (Z a) (A b) ^ 2 ≤
      (1/16 : ℝ)⁻¹ ^ 2 * (𝔼 z : Ξ, 𝔼 w : Ξ, cornerComm e (Z (t z)) (A (t w)) ^ 2) +
        (1 + (1/16 : ℝ)⁻¹) ^ 2 * (8 * 0 + 64 * α) at h
    norm_num at h
    linarith only [h, hMean]
  have hCX := hComm X hX hXB hZX
  have hCY := hComm Y hY hYB hZY
  refine ⟨hCX, hCY, ?_⟩
  let γ := Real.sqrt (256 * μC + 18496 * α)
  have hγ (A : E → U n) (hC : ∀ a b, cornerComm e (Z a) (A b) ^ 2 ≤
      256 * μC + 18496 * α) (a b : E) : cornerComm e (Z a) (A b) ≤ γ := by
    apply (sq_le_sq₀ (by unfold cornerComm atCorner; positivity) (Real.sqrt_nonneg _)).1
    change _ ≤ (Real.sqrt (256 * μC + 18496 * α)) ^ 2
    rw [Real.sq_sqrt (by positivity)]
    exact hC a b
  intro a b
  have h := multiplication_two_variables b₁ s (1/4) (by norm_num) hs e he
    (X ∘ i) (Y ∘ i) Z (fun x y => m x y)
    (by intro x a b; simp only [map_add, LinearMap.add_apply]) (by intro a x b; simp only [map_add])
    α 0 γ (fun x => hXB (i x)) (fun x => hYB (i x)) hZB
    (by intro x y; simp [hX, atCorner, map_add])
    (by intro x y; simp [hY, atCorner, map_add])
    (by intro x y; simp [hZ, atCorner])
    (fun x y => hγ X hCX x (i y)) (fun x y => hγ Y hCY x (i y)) a b
  change cornerMult e (X (i a)) (Y (i b)) (Z (m a b)) ^ 2 ≤
    (1/4 : ℝ)⁻¹ ^ 2 * (𝔼 z : Ω, 𝔼 w : Ω, cornerMult e (X (i (s z))) (Y (i (s w)))
      (Z (m (s z) (s w))) ^ 2) + (1 + (1/4 : ℝ)⁻¹) ^ 2 * (16 * 0 + 8 * γ + 184 * α) at h
  norm_num at h
  change _ ≤ 16 * μM + 25 * (8 * γ + 184 * α)
  linarith only [h, hM]

end

end HaltingLCS.DetectingSupport
