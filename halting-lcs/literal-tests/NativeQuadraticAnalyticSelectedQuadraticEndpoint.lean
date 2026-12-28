import NativeQuadraticAnalyticSelectedActualRoundedPeriodic
import NativeQuadraticAnalyticMarkedModel
import NativeQuadraticAnalyticGates

set_option autoImplicit false
noncomputable section
namespace HaltingLCS.QuadraticSelected
open Matrix Filter Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DesignatedCorner HaltingLCS.DetectingSupport HaltingLCSExtendTable
open SlofstraSixRows (hsDistance)
open scoped Topology

def actualSpec (T : Wang.TileSet)
    (B : NativeQuadraticAnalytic.Bases (NativeQuadraticAnalytic.A T) (NativeQuadraticAnalytic.actualRel T)) :
    Spec where
  A := NativeQuadraticAnalytic.A T
  finiteA := inferInstance
  rels := NativeQuadratic.relators T
  hrel := NativeQuadratic.relators_degree T
  bases := B

def actualMarkExpr (T : Wang.TileSet)
    (B : NativeQuadraticAnalytic.Bases (NativeQuadraticAnalytic.A T) (NativeQuadraticAnalytic.actualRel T))
    (mark : Finset (Fin T.length)) : Mark (actualSpec T B) :=
  ⟨NativeQuadratic.markerExpr mark.toList,
    (NativeQuadratic.marker_degree mark.toList).trans (by decide)⟩

theorem actualMarkedCoeff_eq (T : Wang.TileSet)
    (B : NativeQuadraticAnalytic.Bases (NativeQuadraticAnalytic.A T) (NativeQuadraticAnalytic.actualRel T))
    (mark : Finset (Fin T.length)) :
    literalMarker (actualMarkExpr T B mark) = NativeQuadraticAnalytic.actualMark T mark := rfl

/-- Specialize the generic selected-corner chain to the exact degree-two
marked presentation and its actual bases, without replacing its words
or coefficient spaces. -/
theorem rounded_quadratic_periodic
    (Ω : Ultrafilter ℕ) (tiles : ℕ → Wang.TileSet)
    (B : ∀ n, NativeQuadraticAnalytic.Bases (NativeQuadraticAnalytic.A (tiles n))
      (NativeQuadraticAnalytic.actualRel (tiles n)))
    (marks : ∀ n, Finset (Fin (tiles n).length))
    (r : ℕ) (hr : 4 < r) (dim : ℕ → ℕ) (hd : ∀ n, 0 < dim n)
    (U : ∀ n, Table r → unitary (Matrix (Fin (dim n)) (Fin (dim n)) ℂ))
    (π : ∀ n, NativeQuadraticAnalytic.PairRepr (D := Fin (dim n))
      (NativeQuadraticAnalytic.A (tiles n)) r hr)
    (hMean : Tendsto (fun n => NativeQuadraticAnalytic.rootMean
      (NativeQuadraticAnalytic.A (tiles n)) (NativeQuadraticAnalytic.actualRel (tiles n))
      r hr (U n) (π n) (B n)) (Ω : Filter ℕ) (𝓝 0))
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hRank : 10^(12 : ℕ) ≤ r)
    (hMarker : Tendsto (fun n => max 0 (1/4 -
      hsDistance (NativeQuadraticAnalytic.rootValue (NativeQuadraticAnalytic.A (tiles n))
        r hr (π n) (markerPair r hr)
        (NativeQuadraticAnalytic.firstInclude _ (NativeQuadraticAnalytic.actualMark (tiles n) (marks n)))) 1 ^ 2))
      (Ω : Filter ℕ) (𝓝 0)) :
    ∀ᶠ n in (Ω : Filter ℕ), HasDesignatedPeriodicTiling (tiles n) (marks n) := by
  have h := actual_rounded_periodic Ω (fun n => actualSpec (tiles n) (B n))
    r hr (fun n => actualMarkExpr (tiles n) (B n) (marks n)) dim U π hd hMean hΩ hRank hMarker
  filter_upwards [h] with n hn
  exact NativeQuadraticAnalytic.periodic_of_quadratic_model (tiles n) (marks n) hn

end HaltingLCS.QuadraticSelected
#print axioms HaltingLCS.QuadraticSelected.rounded_quadratic_periodic
