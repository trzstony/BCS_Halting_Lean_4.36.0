import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAuxiliaryAliases
import NativeQuadraticAnalyticSelectedActualCornerIdentities
import ActualSelectedOriginalAction

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 3700
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualSelectedBlock HaltingLCS.ActualCornerErrors
open HaltingLCSExtendSplits HaltingLCSExtendCornerGerm HaltingLCSExtendInput HaltingLCSExtendGerm
open HaltingLCSExtendWords.Base
open BaseRestrictionGap CornerBasisTransfer CornerWordTransport TracialUnitaryQuotient

noncomputable section
variable (Ω : Ultrafilter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr)
variable (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) (Ω : Filter ℕ) (𝓝 0))
local instance (i : ℕ) : Fintype (V1 (T i)) := actualFirstSpaceFintype T i

variable (Q : ∀ i, Matrix (Fin (dimensions dim (actualAmplificationNeed T) i))
  (Fin (dimensions dim (actualAmplificationNeed T) i)) ℂ)
variable (B : ∀ i, CornerCoordinates (Q i))
variable (v : ∀ i, MixKind r × V1 (T i) → CornerUnitary (Q i))

local notation "dd" => dimensions dim (actualAmplificationNeed T)
local notation "dimQ" => (fun n : ℕ => rank (B n))
local notation "W" => actualMixedTuple Ω T r hr mark dim U₀ π hd hMean

variable (R : CornerRoots (Ω : Filter ℕ) (fun n => rank (B n)) (fun n => V1 (T n)) (fun n => V2 (T n))
  (manuscriptGeometry r hr))
variable (hInclude : ∀ n a, R.includeD n a = firstInclude (T n) a)
variable {S : Type} (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) (fun n => V1 (T n)))
variable (hUnit : coords (basisDigit none) = cls (Ω : Filter ℕ) (fun n => V1 (T n)) R.unit)

variable (P : ∀ n, Names (T n) r hr → CornerUnitary (Q n))
variable (hName : ∀ i (q : Root r hr) (a : V2 (T i)), R.T i q.val.1 q.val.2 a =
  compressedName T r hr (dimensions dim (actualAmplificationNeed T)) Q B P i (.root q.val.1 q.val.2 q.property a.val))

variable (hMixed : ∀ a : ∀ i, MixKind r × V1 (T i), Tendsto
  (fun i => ‖(actualMixedTuple Ω T r hr mark dim U₀ π hd hMean i (a i)).val * Q i -
    (v i (a i)).val‖ / Real.sqrt (Q i).trace.re) (Ω : Filter ℕ) (𝓝 0))
variable (hRoot : ∀ (q : Root r hr) (a : ∀ i, V2 (T i)), Tendsto
  (fun i => ‖(actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π i
    (.root q.val.1 q.val.2 q.property (a i).val)).val * Q i -
      (P i (.root q.val.1 q.val.2 q.property (a i).val)).val‖ / Real.sqrt (Q i).trace.re)
    (Ω : Filter ℕ) (𝓝 0))

include hInclude hName hMixed hRoot in
/-- Exact H coefficient columns in the mixed test table and the
second tracial root data agree without equating their polar choices. -/
theorem actualMixed_H_quotient (p : GermRootCoordinates.Pairs r) (a : ∀ n, V1 (T n)) :
    TracialUnitaryQuotient.q Ω dimQ (fun n => cornerUnitary (B n) (v n (.inr p,a n))) =
      ((R.extensionInput coords hUnit).toBase.poly ⟨p.property.1,GermRootCoordinates.pair_allowed p⟩
        (first (coords.symm (cls (Ω : Filter ℕ) (fun n => V1 (T n)) a)))).toMul := by
  let q : Root r hr := ⟨p.val,p.property.1,GermRootCoordinates.pair_allowed p⟩
  let u (n : ℕ) := P n (.root q.val.1 q.val.2 q.property (firstInclude (T n) (a n)).val)
  have he (n : ℕ) : W n (.inr p,a n) =
      actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π n
        (.root q.val.1 q.val.2 q.property (firstInclude (T n) (a n)).val) :=
    actualMixedTuple_H Ω T r hr mark dim U₀ π hd hMean n p (a n)
  have hP : Tendsto (fun n => ‖(W n (.inr p,a n)).val * Q n - (u n).val‖ /
      Real.sqrt (Q n).trace.re) (Ω : Filter ℕ) (𝓝 0) := by
    simpa only [he,u] using hRoot q (fun n => firstInclude (T n) (a n))
  have hg := polar_choices_identical_in_selected_quotient B (Ω : Filter ℕ)
    (fun n => W n (.inr p,a n)) (fun n => v n (.inr p,a n)) u (hMixed _) hP
  refine hg.trans ?_
  rw [R.extend_cls coords hUnit q.property a]
  congr 1
  funext n
  rw [hInclude]
  exact (hName n q _).symm

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualMixed_H_quotient
