import ActualCornerErrors
import ActualCornerErrorsLeakage
import LiteralCoefficientBounds

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

namespace HaltingLCS.ActualCornerErrors

open Matrix Finset
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open HaltingLCSCornerBoundary BaseRestrictionGap HaltingLCSExtendSplits

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

variable (T : Wang.TileSet)

local instance finiteGenerators : Finite (TilingGenerator T.length) :=
  Finite.of_injective (FourRelatorCompiler.index T) (FourRelatorCompiler.index_injective T)

def firstInSecond : V1 T →ₗ[ZMod 2] V2 T :=
  Submodule.inclusion (coefficients_mono (by decide : 8 ≤ 16))

/-- For an actual allowed root-chain pattern, the independent product of
the two literal first coefficient laws is exactly the second law. The
corner conclusion is uniform on the whole degree-sixteen space. -/
theorem actual_product_boundary
    (e : M) (he : e ≠ 0) (hE : e.IsHermitian) (hee : e * e = e)
    (X Y Z : V2 T → U n) (hZ : ∀ x y, Z (x + y) = Z x * Z y)
    {α μ : ℝ} (hα : 0 ≤ α)
    (hX : ∀ a : V1 T, boundary e ‖e‖ (X (firstInSecond T a)) ≤ α)
    (hY : ∀ a : V1 T, boundary e ‖e‖ (Y (firstInSecond T a)) ≤ α)
    (hμ : (𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed,
      atCorner e ((Z (secondLaw T z) : M) -
        (localComm (X (firstInSecond T ((firstLaw T).run z.1)))
          (Y (firstInSecond T ((firstLaw T).run z.2))) : M)) ‖e‖ ^ 2) ≤ μ)
    (a : V2 T) : boundary e ‖e‖ (Z a) ^ 2 ≤ 512 * α ^ 2 + 64 * μ := by
  classical
  let b := Module.finBasis (ZMod 2) (V2 T)
  let _ : Fintype (V2 T) := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  exact product_detecting_boundary b (firstLaw T).run (fun x y => coefficientProduct 8 8 x y)
    (secondLaw_detecting T) e he hE hee (X ∘ firstInSecond T) (Y ∘ firstInSecond T)
    Z hZ hα hX hY hμ a

variable {r : ℕ} {hr : 4 < r}

def leftRoot (p : Chain r hr) : Root r hr :=
  ⟨(p.val.1,p.val.2.1), p.property.1⟩

def rightRoot (p : Chain r hr) : Root r hr :=
  ⟨(p.val.2.1,p.val.2.2), p.property.2.1⟩

def targetRoot (p : Chain r hr) : Root r hr :=
  ⟨(p.val.1,p.val.2.2), p.property.2.2⟩

theorem exists_chain_target (q : Root r hr) : ∃ p : Chain r hr, targetRoot p = q := by
  let K := manuscriptGeometry r hr
  obtain ⟨j, hblock, h1, h2, _, _⟩ :=
    K.get_spare q.property q.val.1 q.val.2 q.val.1 q.val.2
  obtain ⟨h12,h23⟩ := K.via_source q.property hblock h1 h2
  exact ⟨⟨(q.val.1,j,q.val.2),h12,h23,q.property⟩, by
    apply Subtype.ext
    exact Prod.eta _⟩

/-- All allowed entries of the actual corrected root assignment preserve
the selected corner, once the degree-eight boundary bound and the
chosen-corner actual chain side budgets are small. -/
theorem actual_all_root_boundary
    (e : M) (he : e ≠ 0) (hE : e.IsHermitian) (hee : e * e = e)
    (U : Root r hr → V2 T → BaseRestrictionGap.U n)
    (hU : ∀ q a b, U q (a + b) = U q a * U q b)
    {α μ : ℝ} (hα : 0 ≤ α)
    (hSmall : ∀ q (a : V1 T), boundary e ‖e‖ (U q (firstInSecond T a)) ≤ α)
    (hMean : ∀ p : Chain r hr,
      (𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed,
        atCorner e ((U (targetRoot p) (secondLaw T z) : M) -
          (localComm (U (leftRoot p) (firstInSecond T ((firstLaw T).run z.1)))
            (U (rightRoot p) (firstInSecond T ((firstLaw T).run z.2))) : M)) ‖e‖ ^ 2) ≤ μ)
    (q : Root r hr) (a : V2 T) :
    boundary e ‖e‖ (U q a) ^ 2 ≤ 512 * α ^ 2 + 64 * μ := by
  obtain ⟨p, rfl⟩ := exists_chain_target q
  exact actual_product_boundary T e he hE hee (U (leftRoot p)) (U (rightRoot p))
    (U (targetRoot p)) (hU _) hα (hSmall _) (hSmall _) (hMean p) a

end
end HaltingLCS.ActualCornerErrors
