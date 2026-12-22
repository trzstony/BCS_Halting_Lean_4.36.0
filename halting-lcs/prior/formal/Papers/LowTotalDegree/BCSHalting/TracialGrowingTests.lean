module

public import Papers.LowTotalDegree.BCSHalting.TracialQuotientAction
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Tactic

/-! A fixed finite-size identity is eventually in the growing precision
budget. Its vanishing tested error therefore gives an exact identity along
one fixed nonprincipal ultrafilter. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialGrowingTests

open Filter Topology TracialUnitaryQuotient TracialQuotientAction SlofstraSixRows
open BaseRestrictionGap (U)

def precisionUltrafilter : Ultrafilter ℕ := Ultrafilter.of atTop

theorem precisionUltrafilter_le : (precisionUltrafilter : Filter ℕ) ≤ atTop :=
  Ultrafilter.of_le _

variable {ι I K : Type} (ω : Filter ι) (dim : ι → ℕ)

theorem tendsTo_tested_relator (r : K → FreeGroup I)
    (φ : (i : ι) → FreeGroup I →* U (Fin (dim i))) (size : K → ℕ) (precision : ι → ℕ)
    (hPrecision : Tendsto precision ω atTop)
    (err : ι → ℝ) (hErr : Tendsto err ω (𝓝 0))
    (hTest : ∀ i k, size k ≤ precision i → hsDistance (φ i (r k)) 1 ≤ err i) (k : K) :
    Tendsto (fun i => hsDistance (φ i (r k)) 1) ω (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hErr
  · exact Eventually.of_forall fun _ => distance_nonneg _ _
  · exact (hPrecision.eventually_ge_atTop (size k)).mono fun i hi => hTest i k hi

/-- Relations verified on each growing local list produce an exact action on
the ambient matrix quotient. A uniform surviving word can separately be
kept using the injectivity theorem for the unitary-to-matrix embedding. -/
def testedAction (r : K → FreeGroup I)
    (φ : (i : ι) → FreeGroup I →* U (Fin (dim i))) (size : K → ℕ) (precision : ι → ℕ)
    (hPrecision : Tendsto precision ω atTop) (err : ι → ℝ) (hErr : Tendsto err ω (𝓝 0))
    (hTest : ∀ i k, size k ≤ precision i → hsDistance (φ i (r k)) 1 ≤ err i) :
    PresentedGroup (Set.range r) →* RingAut (TracialMatrixQuotient.RingQuotient dim ω) :=
  exactAction dim ω (presentedHom ω dim r φ (tendsTo_tested_relator ω dim r φ
    size precision hPrecision err hErr hTest))

end Papers.LowTotalDegree.BCSHalting.TracialGrowingTests
