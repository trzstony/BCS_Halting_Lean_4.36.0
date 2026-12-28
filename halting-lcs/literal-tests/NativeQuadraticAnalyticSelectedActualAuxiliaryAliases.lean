import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedV1Boundary
import NativeQuadraticAnalyticSelectedActualAmplifiedRootOperations
import ActualSelectedAuxiliaryCommute
import NativeQuadraticAnalyticSelectedActualCornerIdentities

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4100
set_option quotPrecheck false
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open scoped Topology
open HaltingLCS.AuxiliaryGap HaltingLCS.DetectingSupport
open HaltingLCS.ActualSelectedBlock HaltingLCS.ActualCornerErrors
open HaltingLCSCornerBoundary HaltingLCSExtendSplits HaltingLCSExtendCornerGerm
open HaltingLCSExtendInput HaltingLCSExtendGerm HaltingLCSExtendWords.Base
open BaseRestrictionGap SlofstraSixRows CornerBasisTransfer CornerWordTransport

noncomputable section
local instance : Fintype {a : Fin 3 × Fin 3 // a.1 ≠ a.2} := MatrixMachineWitness.offDiagonalFintype 3
variable (Ω : Ultrafilter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr)
variable (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) (Ω : Filter ℕ) (𝓝 0))

local instance (i : ℕ) : Fintype (V1 (T i)) := actualFirstSpaceFintype T i

abbrev MixKind (r : ℕ) := Seed ⊕ GermRootCoordinates.Pairs r

def actualMixedTuple := actualMixedRoot dim (actualAmplificationNeed T)
  (GermRootCoordinates.family (firstApprox Ω T r hr mark dim U₀ π hd hMean))

theorem actualMixedTuple_aux (i : ℕ) (s : Seed) (a : V1 (T i)) :
    actualMixedTuple Ω T r hr mark dim U₀ π hd hMean i (.inl s,a) =
      auxiliaryTuple dim (actualAmplificationNeed T) s i := rfl

theorem actualMixedTuple_H (i : ℕ) (p : GermRootCoordinates.Pairs r) (a : V1 (T i)) :
    actualMixedTuple Ω T r hr mark dim U₀ π hd hMean i (.inr p,a) =
      actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π i
        (.root p.val.1 p.val.2 ⟨p.property.1, GermRootCoordinates.pair_allowed p⟩ (firstInclude (T i) a).val) := by
  let h : (manuscriptGeometry r hr).Allowed p.val.1 p.val.2 := ⟨p.property.1, GermRootCoordinates.pair_allowed p⟩
  let q : Root r hr := ⟨p.val,h⟩
  exact amplified_v1_root_H Ω T r hr mark dim U₀ π hd hMean i q a p.property.2

local notation "W" => actualMixedTuple Ω T r hr mark dim U₀ π hd hMean
local notation "ad" => dimensions dim (actualAmplificationNeed T)

theorem actual_mixed_uniform_polar (i : ℕ) (Q : Matrix (Fin (ad i)) (Fin (ad i)) ℂ)
    (hQ : 0 < Q.trace.re)
    (v : MixKind r × V1 (T i) → CornerUnitary Q)
    (hEdit : ∀ s, (‖(W i s).val * Q - (v s).val‖ / Real.sqrt Q.trace.re) ^ 2 ≤
      cutEnergy Q (W i s) Q)
    (s : MixKind r × V1 (T i)) :
    ‖(W i s).val * Q - (v s).val‖ / Real.sqrt Q.trace.re ≤
      Real.sqrt ((2 * Fintype.card (MixKind r) : ℝ) * localLeakage (W i) Q) := by
  have had (j : ℕ) := HaltingLCS.AuxiliaryGap.GermALTCenterPartition.amplified_dim_pos (D := fun i => V1 (T i)) hd j
  let _ : Nonempty (Fin (ad i)) := ⟨⟨0,had i⟩⟩
  let _ : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)
  have h := mixed_cutEnergy_le_localLeakage (firstBasis (T i)) (fun k a => W i (k,a)) Q hQ
    (actual_mixed_kind_is_additive_or_auxiliary Ω T r hr mark dim U₀ π hd hMean i) s
  have hC : 0 ≤ (2 * Fintype.card (MixKind r) : ℝ) * localLeakage (W i) Q :=
    mul_nonneg (by positivity) (localLeakage_nonneg (W i) Q)
  exact (Real.le_sqrt (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hC).mpr ((hEdit s).trans h)

theorem actual_mixed_editBound_null (Q : ∀ i, Matrix (Fin (ad i)) (Fin (ad i)) ℂ)
    (hLeak : Tendsto (fun i => localLeakage (W i) (Q i)) (Ω : Filter ℕ) (𝓝 0)) :
    Tendsto (fun i => Real.sqrt ((2 * Fintype.card (MixKind r) : ℝ) * localLeakage (W i) (Q i)))
      (Ω : Filter ℕ) (𝓝 0) := by
  simpa only [mul_zero,Real.sqrt_zero] using (hLeak.const_mul (2 * Fintype.card (MixKind r) : ℝ)).sqrt

theorem amplified_literal_commutes_auxiliary (q : Root r hr) (a : ∀ i, V2 (T i))
    (s : Seed) (i : ℕ) :
    Commute (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π i
        (.root q.val.1 q.val.2 q.property (a i).val))
      (auxiliaryTuple dim (actualAmplificationNeed T) s i) := by
  let u (i : ℕ) := rootValue (T i) r hr (π i) q (a i)
  have h := originalSequence_commutes_auxiliary dim (actualAmplificationNeed T) u s
  have hh := congrFun h.eq i
  have hroot : actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π i
      (.root q.val.1 q.val.2 q.property (a i).val) =
      ampAt dim (actualAmplificationNeed T) i (u i) := by
    change namedRoot (T i) r hr (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π i) q (a i) = _
    rw [amplified_namedRoot]
    rfl
  rw [hroot]
  exact hh

/-- Matching two choices on an auxiliary family requires only its
literal coordinate independence from the unused coefficient labels. -/
theorem actual_auxiliary_constant_class (Q : ∀ i, Matrix (Fin (ad i)) (Fin (ad i)) ℂ)
    (B : ∀ i, CornerCoordinates (Q i))
    (v : ∀ i, MixKind r × V1 (T i) → CornerUnitary (Q i))
    (hEdit : ∀ (s : ∀ i, MixKind r × V1 (T i)), Tendsto
      (fun i => ‖(W i (s i)).val * Q i - (v i (s i)).val‖ / Real.sqrt (Q i).trace.re)
      (Ω : Filter ℕ) (𝓝 0))
    (s : Seed) (a : ∀ i, V1 (T i)) :
    TracialUnitaryQuotient.q Ω (fun i => rank (B i)) (fun i => cornerUnitary (B i) (v i (.inl s,a i))) =
      TracialUnitaryQuotient.q Ω (fun i => rank (B i)) (fun i => cornerUnitary (B i) (v i (.inl s,0))) := by
  apply polar_choices_identical_in_selected_quotient B (Ω : Filter ℕ)
    (fun i => auxiliaryTuple dim (actualAmplificationNeed T) s i) _ _
  · simpa only [actualMixedTuple_aux] using hEdit (fun i => (.inl s,a i))
  · simpa only [actualMixedTuple_aux] using hEdit (fun i => (.inl s,0))

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualMixedTuple_aux
#print axioms HaltingLCS.QuadraticSelected.actualMixedTuple_H

#print axioms HaltingLCS.QuadraticSelected.actual_mixed_uniform_polar
#print axioms HaltingLCS.QuadraticSelected.actual_mixed_editBound_null

#print axioms HaltingLCS.QuadraticSelected.amplified_literal_commutes_auxiliary
#print axioms HaltingLCS.QuadraticSelected.actual_auxiliary_constant_class
