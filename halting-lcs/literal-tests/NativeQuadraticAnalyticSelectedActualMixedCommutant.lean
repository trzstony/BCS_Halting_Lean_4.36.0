import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAuxiliaryAliases
import ActualSelectedRelativeCommutant

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
open scoped BigOperators Topology Matrix.Norms.Frobenius Pointwise

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualSelectedBlock HaltingLCS.ActualCornerErrors
open HaltingLCSExtendSplits HaltingLCSExtendCornerGerm HaltingLCSExtendInput HaltingLCSExtendGerm
open HaltingLCSExtendWords.Base
open BaseRestrictionGap CornerBasisTransfer CornerWordTransport TracialUnitaryQuotient
open TracialMatrixQuotient TracialQuotientAction
open CornerCoordinateMatrix CornerExpectationCoordinates CenterRankClassAlgebra CenterRankExpectation BlockDiagonalGap
open CenterSelectedLocalCommutant

noncomputable section
local instance : Fintype {a : Fin 3 × Fin 3 // a.1 ≠ a.2} := MatrixMachineWitness.offDiagonalFintype 3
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
local notation "dimQ" => (fun n : ℕ => CornerBasisTransfer.rank (B n))
local notation "W" => actualMixedTuple Ω T r hr mark dim U₀ π hd hMean

local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (hTr : ∀ i, 0 < (Q i).trace.re)
variable (hLeak : Tendsto (fun i => localLeakage (actualMixedTuple Ω T r hr mark dim U₀ π hd hMean i) (Q i)) (Ω : Filter ℕ) (𝓝 0))
variable (hPolar : ∀ i s, (‖(actualMixedTuple Ω T r hr mark dim U₀ π hd hMean i s).val * Q i - (v i s).val‖ / Real.sqrt (Q i).trace.re) ^ 2 ≤
  cutEnergy (Q i) (actualMixedTuple Ω T r hr mark dim U₀ π hd hMean i s) (Q i))
variable (C : ℝ) (ρ : ℕ → ℝ) (hρ : Tendsto ρ (Ω : Filter ℕ) (𝓝 0))

include hTr hLeak hPolar hρ in
/-- Identify the relative commutant using the literal mean on the growing
alphabet. Uniformity is proved before polar compression. -/
theorem actual_mixed_relative_commutant
    (n m : ∀ i, J i → ℕ) [∀ i j, NeZero (m i j)]
    (E : ∀ i, CenterMaskedRankModel.Model (n i) (m i) ≃⋆ₐ[ℂ] Matrix
      (Fin (dimensions dim (actualAmplificationNeed T) i))
      (Fin (dimensions dim (actualAmplificationNeed T) i)) ℂ)
    (hQ : ∀ i, Q i ∈ rankAlgebra (n i) (m i) (E i))
    (hNear : ∀ i (X : LocalContraction (Q i)),
      ‖(X.val - CenterRankExpectation.ambient (n i) (m i) (E i) X.val : Matrix (Fin (dd i)) (Fin (dd i)) ℂ)‖ ^ 2 / (Q i).trace.re ≤
        C * (𝔼 s, cutEnergy (Q i) (v i s).val X.val) + ρ i)
    (hRev : ∀ i (X : LocalContraction (Q i)), CenterRankExpectation.ambient (n i) (m i) (E i) (X.val : Matrix (Fin (dd i)) (Fin (dd i)) ℂ) = X.val →
      (𝔼 s, cutEnergy (Q i) (v i s).val X.val) ≤ ρ i)
    (x : RingQuotient dimQ (Ω : Filter ℕ)) :
    x ∈ relativeCommutant B v (Ω : Filter ℕ) ↔
      ∃ X : BSeq dimQ,
        (∀ i, up (B i) (X.val i) ∈ rankAlgebra (n i) (m i) (E i)) ∧
          TracialMatrixQuotient.q dimQ (Ω : Filter ℕ) X = x := by
  let _ (i : ℕ) : Nonempty (Fin (dimensions dim (actualAmplificationNeed T) i)) :=
    ⟨⟨0, GermALTCenterPartition.amplified_dim_pos (D := fun i => V1 (T i)) hd i⟩⟩
  let K : ℝ := 2 * Fintype.card (MixKind r)
  let p (i : ℕ) := Real.sqrt (K * localLeakage (W i) (Q i))
  have hK : 0 ≤ K := by positivity
  have hp : Tendsto p (Ω : Filter ℕ) (𝓝 0) :=
    actual_mixed_editBound_null Ω T r hr mark dim U₀ π hd hMean Q hLeak
  have hp₀ (i : ℕ) : 0 ≤ p i := Real.sqrt_nonneg _
  have hEdit (i : ℕ) (s : MixKind r × V1 (T i)) :
      ‖(W i s).val * Q i - (v i s).val‖ / Real.sqrt (Q i).trace.re ≤ p i :=
    actual_mixed_uniform_polar Ω T r hr mark dim U₀ π hd hMean i (Q i) (hTr i) (v i) (hPolar i) s
  have hUniform (i : ℕ) (X : LocalContraction (Q i)) (s : MixKind r × V1 (T i)) :
      cutEnergy (Q i) (W i s) X.val ≤ K * (𝔼 t, cutEnergy (Q i) (W i t) X.val) :=
    mixed_sections_uniform (firstBasis (T i)) (fun k a => W i (k,a))
      (actual_mixed_kind_is_additive_or_auxiliary Ω T r hr mark dim U₀ π hd hMean i) (hTr i) X.val s
  have hNear' := Eventually.of_forall (f := (Ω : Filter ℕ)) hNear
  have hRev' := Eventually.of_forall (f := (Ω : Filter ℕ)) hRev
  exact relative_commutant_of_actual_mean B W v n m E hQ
    (Ω : Filter ℕ) C K hK ρ p hρ hp hp₀ hEdit hUniform hNear' hRev' x

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_mixed_relative_commutant
