import ActualSelectedSampleResiduals

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.ActualCornerErrors
open Matrix Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCSCornerBoundary BaseRestrictionGap HaltingLCS.DetectingSupport
open HaltingLCS.LiteralTests HaltingLCS.ActualSelectedBlock

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (V : Names T r hr → U n)
local instance : Finite (TilingGenerator T.length) :=
  Finite.of_injective (FourRelatorCompiler.index T) (FourRelatorCompiler.index_injective T)

def cornerCompatLoss (β μ : ℝ) (count : ℕ) : ℝ :=
  256 * (10 * (count : ℝ) * μ + 32*β^2) + 18496 * β

theorem actual_compat_uniform_sq (e : M) (he : e ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (hRoot : ∀ q a, boundary e ‖e‖ (namedRoot T r hr V q a) ≤ β)
    (hAdd : ∀ q a b, namedRoot T r hr V q (a+b) = namedRoot T r hr V q a * namedRoot T r hr V q b)
    (p : Compat r hr) (a b : V2 T) :
    cornerComm e (namedRoot T r hr V p.val.1 a) (namedRoot T r hr V p.val.2 b) ^ 2 ≤
      cornerCompatLoss β (literalCornerBudget T r hr V e) (Fintype.card (Compat r hr)) := by
  let basis := Module.finBasis (ZMod 2) (V2 T)
  let _ : Fintype (V2 T) := Fintype.ofEquiv _ basis.equivFun.symm.toEquiv
  let X := namedRoot T r hr V p.val.1
  let Y := namedRoot T r hr V p.val.2
  have h := commutation_two_variables basis (secondLaw T) (1/16) (by norm_num) (secondLaw_detecting T)
    e he X Y β 0 (hRoot _) (hRoot _) (by intro x y; simp [X,hAdd,atCorner])
    (by intro x y; simp [Y,hAdd,atCorner]) a b
  change cornerComm e (X a) (Y b) ^ 2 ≤
    (1/16 : ℝ)⁻¹ ^ 2 * (𝔼 z, 𝔼 w, cornerComm e (X (secondLaw T z)) (Y (secondLaw T w)) ^ 2) +
    (1+(1/16 : ℝ)⁻¹)^2 * (8 * 0 + 64 * β) at h
  have hM := actual_comm_sample_mean T r hr V e he β hβ hRoot p
  change (𝔼 z, 𝔼 w, cornerComm e (X (secondLaw T z)) (Y (secondLaw T w)) ^ 2) ≤ _ at hM
  have hk : (1/16 : ℝ)⁻¹ = 16 := by norm_num
  rw [hk] at h
  unfold cornerCompatLoss
  change cornerComm e (X a) (Y b) ^ 2 ≤ _
  linarith only [h,hM]

def cornerMultLoss (β μC μM : ℝ) : ℝ :=
  16 * μM + 25 * (8 * Real.sqrt (256 * μC + 18496 * β) + 184 * β)

theorem actual_chain_uniform_sq (e : M) (he : e ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (hRoot : ∀ q a, boundary e ‖e‖ (namedRoot T r hr V q a) ≤ β)
    (hAdd : ∀ q a b, namedRoot T r hr V q (a+b) = namedRoot T r hr V q a * namedRoot T r hr V q b)
    (p : Chain r hr) (a b : V1 T) :
    cornerMult e (namedRoot T r hr V (chainLeft r hr p) (firstInclude T a))
      (namedRoot T r hr V (chainRight r hr p) (firstInclude T b))
      (namedRoot T r hr V (chainOut r hr p) (coefficientProduct 8 8 a b)) ^ 2 ≤
      cornerMultLoss β
        (10 * Fintype.card (Compat r hr) * literalCornerBudget T r hr V e + 32*β^2)
        (2 * chainCornerBudget T r hr V e p + 32*β^2) := by
  let B₁ := firstBasis T
  let B₂ := Module.finBasis (ZMod 2) (V2 T)
  let _ : Fintype (V1 T) := Fintype.ofEquiv _ B₁.equivFun.symm.toEquiv
  let _ : Fintype (V2 T) := Fintype.ofEquiv _ B₂.equivFun.symm.toEquiv
  let pL : Compat r hr := ⟨(chainOut r hr p, chainLeft r hr p),
    p.property.2.2.1.symm, p.property.1.1⟩
  let pR : Compat r hr := ⟨(chainOut r hr p, chainRight r hr p),
    p.property.2.1.1.symm, p.property.2.2.1⟩
  have hC0 : 0 ≤ 10 * (Fintype.card (Compat r hr) : ℝ) *
      literalCornerBudget T r hr V e + 32*β^2 := by
    have h := literalCornerBudget_nonneg T r hr V e
    positivity
  exact (compatible_and_multiplication B₁ B₂ (firstLaw T).run (secondLaw T) (firstLaw T).detects
    (secondLaw_detecting T) (firstInclude T) (coefficientProduct 8 8)
    e he (namedRoot T r hr V (chainLeft r hr p)) (namedRoot T r hr V (chainRight r hr p))
    (namedRoot T r hr V (chainOut r hr p)) (hAdd _) (hAdd _) (hAdd _) β _ _ hβ hC0
    (hRoot _) (hRoot _) (hRoot _)
    (actual_comm_sample_mean T r hr V e he β hβ hRoot pL)
    (actual_comm_sample_mean T r hr V e he β hβ hRoot pR)
    (actual_mult_sample_mean T r hr V e he β hβ hRoot p)).2.2 a b

end
end HaltingLCS.ActualCornerErrors

#print axioms HaltingLCS.ActualCornerErrors.actual_compat_uniform_sq

#print axioms HaltingLCS.ActualCornerErrors.actual_chain_uniform_sq
