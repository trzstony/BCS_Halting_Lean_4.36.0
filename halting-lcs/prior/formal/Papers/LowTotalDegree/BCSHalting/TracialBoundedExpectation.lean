module

public import Papers.LowTotalDegree.BCSHalting.TracialDenseBounds
public import Papers.LowTotalDegree.BCSHalting.TracialL2Projection
public import Papers.LowTotalDegree.BCSHalting.TracialHilbertAction
public import Papers.LowTotalDegree.BCSHalting.HilbertOrbitExpectation
import Mathlib.Tactic

/-! The fixed-vector projection preserves the bounded matrix algebra:
unitary conjugation preserves every multiplication bound, each such
bound gives a closed convex set in L², and the expectation lies in the
closed convex hull of the orbit. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBoundedExpectation

open Filter Topology UniformSpace Matrix TracialMatrixQuotient TracialLimitFunctional
open TracialHilbertAction TracialQuotientAction TracialBoundedClosure TracialBoundedAlgebra
open TracialActionGeometry
open BaseRestrictionGap (U)
open SlofstraSixRows (frobenius_unitary_mul frobenius_mul_unitary)
open TracialUnitaryQuotient (GroupQuotient)
open scoped Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

export TracialDenseBounds (dense dense_norm_limit dense_dist_limit denseCarrier_convex)

def boundedCarrier (K : ℝ) : Set (L2 dim Ω) :=
  carrier (H := L2 dim Ω) dim (dense dim Ω) K

variable {G : Type} [Monoid G]

theorem dense_conjugated (φ : G →* GroupQuotient (↑Ω : Filter ℕ) dim) (g : G)
    (A : TracialUnitaryQuotient.Seqs dim) (B : BSeq dim)
    (he : TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim A = φ g) :
    dense dim Ω (conjugated dim A B) = actValue (G := G) (ι := ℕ) dim Ω φ g (dense dim Ω B) := by
  have h1 :
      exactAction (G := G) (ι := ℕ) dim (↑Ω : Filter ℕ) φ g (q dim Ω B) =
        q dim Ω (conjugated dim A B) := by
    change inner (embedUnits dim (↑Ω : Filter ℕ) (φ g)) (q dim Ω B) = _
    rw [← he]
    exact exactAction_mk_apply dim (↑Ω : Filter ℕ) A B
  calc
    _ = coeL2 dim Ω (q dim Ω (conjugated dim A B)) := rfl
    _ = coeL2 dim Ω (exactAction (G := G) (ι := ℕ) dim (↑Ω : Filter ℕ) φ g (q dim Ω B)) :=
      congrArg (coeL2 dim Ω) h1.symm
    _ = actValue (G := G) (ι := ℕ) dim Ω φ g (dense dim Ω B) :=
      (action_coe (G := G) (ι := ℕ) dim Ω φ g (q dim Ω B)).symm

theorem denseCarrier_invariant (φ : G →* GroupQuotient (↑Ω : Filter ℕ) dim) (K : ℝ)
    (g : G) (x : L2 dim Ω) (hx : x ∈ boundedCarrier dim Ω K) :
    actValue (G := G) (ι := ℕ) dim Ω φ g x ∈ boundedCarrier dim Ω K := by
  obtain ⟨B, hB, rfl⟩ := hx
  obtain ⟨A, he⟩ := QuotientGroup.mk_surjective (φ g)
  exact ⟨conjugated dim A B, bound_conjugated dim A B hB, dense_conjugated dim Ω φ g A B he⟩

theorem denseCarrier_closed (hΩ : (Ω : Filter ℕ) ≤ atTop) (K : ℝ) (hK : 0 ≤ K) :
    IsClosed (boundedCarrier dim Ω K) := by
  exact carrier_closed (H := L2 dim Ω) dim (↑Ω : Filter ℕ) (tendsto_id.mono_left hΩ)
    (dense dim Ω) (dense_dist_limit dim Ω) K hK

/-- The L² fixed projection sends the same uniformly bounded ball into
itself. In particular the output is represented by a bounded matrix
sequence, not merely by a vector in the completion. -/
theorem expectation_preserves_bound (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : G →* GroupQuotient (↑Ω : Filter ℕ) dim)
    (K : ℝ) (hK : 0 ≤ K) (A : BSeq dim) (hA : BoundBy dim K A) :
    TracialL2Projection.projectValue (G := G) (ι := ℕ) dim Ω φ (dense dim Ω A) ∈
      boundedCarrier dim Ω K := by
  exact HilbertOrbitExpectation.expectation_in_invariant_convex (H := L2 dim Ω)
    (action (G := G) (ι := ℕ) dim Ω φ) (dense dim Ω A) (boundedCarrier dim Ω K)
    ⟨A, hA, rfl⟩ (denseCarrier_closed dim Ω hΩ K hK)
    (denseCarrier_convex dim Ω K) (denseCarrier_invariant dim Ω φ K)

end Papers.LowTotalDegree.BCSHalting.TracialBoundedExpectation
