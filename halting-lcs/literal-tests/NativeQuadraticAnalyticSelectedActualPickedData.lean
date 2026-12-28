import NativeQuadraticAnalyticSelectedActualCornerErrorsComposition
import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedRootOperations
import NativeQuadraticAnalyticSelectedActualBinaryAcross
import NativeQuadraticAnalyticSelectedActualSecondBoundaryUpgrade
import NativeQuadraticAnalyticSelectedActualPermutationUniform
import NativeQuadraticAnalyticSelectedActualCornerIdentities

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.DetectingSupport
open HaltingLCS.ActualCornerErrors
open HaltingLCSCornerBoundary HaltingLCSRootWords HaltingLCSExtendSplits
open HaltingLCSExtendCornerGerm HaltingLCSExtendTable
open BaseRestrictionGap CornerBasisTransfer CornerWordTransport

noncomputable section
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr)
local notation "nd" => actualAmplificationNeed T
local notation "dd" => dimensions dim (actualAmplificationNeed T)

variable (Q : ∀ i, Matrix (Fin (dimensions dim (actualAmplificationNeed T) i))
  (Fin (dimensions dim (actualAmplificationNeed T) i)) ℂ)
variable (hQ : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i, Q i*Q i = Q i) (hne : ∀ i, Q i ≠ 0)
variable (B : ∀ i, CornerCoordinates (Q i))
variable (α : ℕ → ℝ) (hα : Tendsto α (Ω : Filter ℕ) (𝓝 0))
variable (hα0 : ∀ i, 0 ≤ α i)
variable (hFirst : ∀ i p a, boundary (Q i) ‖Q i‖
  (namedRoot (T i) r hr (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π i) p
    (firstInclude (T i) a)) ≤ α i)
variable (hLit : Tendsto (fun i => literalCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i)) (Ω : Filter ℕ) (𝓝 0))
variable (hChain : ∀ p : Chain r hr, Tendsto (fun i => chainCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i) p)
  (Ω : Filter ℕ) (𝓝 0))
variable (hTab : Tendsto (fun i => tableCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i)) (Ω : Filter ℕ) (𝓝 0))

def pickedAllRootBound (i : ℕ) : ℝ := rootBoundaryBudget (α i) (totalChainCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i))
def pickedBinaryBound (i : ℕ) : ℝ :=
  binaryBoundaryBudget (maximumBinaryLength r hr) (α i) (tableCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i))

include hne hQ hQQ hα0 hFirst in
theorem pickedAllRootBound_correct (i : ℕ) (p : Root r hr) (a : V2 (T i)) :
    boundary (Q i) ‖Q i‖ (namedRoot (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) p a) ≤
      pickedAllRootBound T r hr mark dim U₀ π Q α i :=
  actual_named_v2_boundary (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i) (hne i) (hQ i) (hQQ i)
    (amplified_namedRoot_add T r hr mark dim U₀ π i) (α i) (hα0 i) (hFirst i) p a

include hne hQ hQQ hα0 hFirst in
theorem pickedBinaryBound_correct (i : ℕ) (g : Table r) :
    boundary (Q i) ‖Q i‖ ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i (.binary g)) ≤ pickedBinaryBound T r hr mark dim U₀ π Q α i := by
  apply binary_all_boundary T r hr dd Q (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i (hne i) (hQ i) (hQQ i) (α i) (hα0 i) _ g
  intro p
  have h₁ : (firstInclude (T i) (firstUnit (T i))).val = 1 := rfl
  have h := hFirst i ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩ (firstUnit (T i))
  simpa only [namedRoot,h₁] using h

def pickedPolar (i : ℕ) (a : Names (T i) r hr) : CornerUnitary (Q i) :=
  chosenPolar (Q i) (hQ i) (hQQ i) ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i a)

def pickedEdit (i : ℕ) :=
  pickedAllRootBound T r hr mark dim U₀ π Q α i + pickedBinaryBound T r hr mark dim U₀ π Q α i

include hα hChain hTab in
theorem pickedEdit_null : Tendsto (pickedEdit T r hr mark dim U₀ π Q α) (Ω : Filter ℕ) (𝓝 0) := by
  have hR := rootBoundaryBudget_tendsto α _ hα (total_chain_null (Ω : Filter ℕ) T r hr dd (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) Q hChain)
  have hT := binaryBudget_tendsto (Ω : Filter ℕ) (maximumBinaryLength r hr) α _ hα hTab
  change Tendsto (fun i => pickedAllRootBound T r hr mark dim U₀ π Q α i + pickedBinaryBound T r hr mark dim U₀ π Q α i) (Ω : Filter ℕ) (𝓝 0)
  simpa only [pickedAllRootBound,pickedBinaryBound,add_zero] using hR.add hT

include hne hα0 hFirst in
theorem pickedPolar_edit (i : ℕ) (a : Names (T i) r hr) :
    ‖((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i a).val * Q i - (pickedPolar T r hr mark dim U₀ π Q hQ hQQ i a).val‖ / ‖Q i‖ ≤
      pickedEdit T r hr mark dim U₀ π Q α i := by
  exact (chosenPolar_error (Q i) (hQ i) (hQQ i) ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i a)).trans
    (amplified_all_boundary T r hr mark dim U₀ π i (Q i) _ _
      (Real.sqrt_nonneg _) (binaryBudget_nonneg _ _ _)
      (pickedAllRootBound_correct T r hr mark dim U₀ π Q hQ hQQ hne α hα0 hFirst i)
      (pickedBinaryBound_correct T r hr mark dim U₀ π Q hQ hQQ hne α hα0 hFirst i) a)

include hQ hQQ hne hα hα0 hFirst hTab in
theorem pickedPermutation_null
    (hPerm : Tendsto (fun i => permCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i)) (Ω : Filter ℕ) (𝓝 0))
    (σ : Permutations r) (p : Root r hr) (a : ∀ i, V1 (T i)) :
    Tendsto (fun i => atCorner (Q i) (permutationDifference (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) σ p (a i)) ‖Q i‖)
      (Ω : Filter ℕ) (𝓝 0) := by
  let b := pickedBinaryBound T r hr mark dim U₀ π Q α
  have hB : Tendsto b (Ω : Filter ℕ) (𝓝 0) :=
    binaryBudget_tendsto (Ω : Filter ℕ) (maximumBinaryLength r hr) α _ hα hTab
  have hM := ((hPerm.const_mul (16 * (Fintype.card (Permutations r × Root r hr) : ℝ))).add
    ((hB.pow 2).const_mul 72)).add (hα.const_mul 400)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hM
  refine HaltingLCSExtendUniform.tendsto_of_sq_bound (fun _ => by unfold atCorner; positivity) ?_ hM
  intro i
  exact actual_permutation_uniform_sq (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i) (hne i) σ p (α i) (b i)
    (hα0 i) (binaryBudget_nonneg _ _ _)
    (pickedBinaryBound_correct T r hr mark dim U₀ π Q hQ hQQ hne α hα0 hFirst i _)
    (fun q u v => by
      rw [map_add]
      exact amplified_namedRoot_add T r hr mark dim U₀ π i q _ _)
    (hFirst i) (a i)

include hα hChain in
theorem pickedAllRootBound_null :
    Tendsto (pickedAllRootBound T r hr mark dim U₀ π Q α) (Ω : Filter ℕ) (𝓝 0) :=
  rootBoundaryBudget_tendsto α _ hα (total_chain_null (Ω : Filter ℕ) T r hr dd (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) Q hChain)

local notation "pol" => pickedPolar T r hr mark dim U₀ π Q hQ hQQ
local notation "edit" => pickedEdit T r hr mark dim U₀ π Q α
local notation "bd" => pickedAllRootBound T r hr mark dim U₀ π Q α
local notation "hEdit" => pickedEdit_null Ω T r hr mark dim U₀ π Q α hα hChain hTab
local notation "hPol" => pickedPolar_edit T r hr mark dim U₀ π Q hQ hQQ hne α hα0 hFirst

theorem pickedEdit_nonneg (i : ℕ) : 0 ≤ edit i :=
  add_nonneg (Real.sqrt_nonneg _) (binaryBudget_nonneg _ _ _)

def pickedRootData :
    CornerRoots (Ω : Filter ℕ) (fun i => rank (B i)) (fun i => V1 (T i)) (fun i => V2 (T i))
      (manuscriptGeometry r hr) :=
  selectedActualSecondRootData Ω T r hr dd Q hQ hQQ hne B (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) (rootPolars T r hr dd Q pol)
    edit hEdit (pickedEdit_nonneg T r hr mark dim U₀ π Q α)
    (fun i p a => hPol i (.root p.val.1 p.val.2 p.property a.val))
    bd (pickedAllRootBound_null Ω T r hr mark dim U₀ π Q α hα hChain) (fun _ => Real.sqrt_nonneg _)
    (pickedAllRootBound_correct T r hr mark dim U₀ π Q hQ hQQ hne α hα0 hFirst)
    (amplified_namedRoot_add T r hr mark dim U₀ π)
    (amplified_namedRoot_zero T r hr mark dim U₀ π) hLit hChain

def pickedBinaryHom :
    Table r →* HaltingLCSExtendTraceGerm.Target (Ω : Filter ℕ) (fun i => rank (B i)) :=
  compressedBinaryHom Ω T r hr dd Q hQ hQQ hne B (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) pol edit hEdit
    (pickedEdit_nonneg T r hr mark dim U₀ π Q α) hPol hTab

local notation "R" => pickedRootData Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab

theorem pickedRootData_include (i : ℕ) (a : V1 (T i)) : (R).includeD i a = firstInclude (T i) a := rfl
theorem pickedRootData_unit (i : ℕ) : (R).unit i = firstUnit (T i) := rfl
theorem pickedRootData_beta (i : ℕ) (a b : V1 (T i)) :
    (R).beta i a b = coefficientProduct 2 2 a b := rfl

theorem pickedRootData_compatible (i : ℕ) (p : Root r hr) (a : V2 (T i)) :
    (R).T i p.val.1 p.val.2 a =
      compressedName T r hr dd Q B pol i (.root p.val.1 p.val.2 p.property a.val) :=
  compressedRoot_at T r hr dd Q B (rootPolars T r hr dd Q pol) i p a

theorem picked_relator_killed (a : ∀ i, Rel (T i)) :
    ((R).root (i0 r hr) (i1 r hr) (HaltingLCSExtendGerm.cls (Ω : Filter ℕ) (fun n => V2 (T n))
      (fun n => relInclude (T n) (a n)))).toMul = 1 :=
  true_relator_root_killed Ω T r hr dd Q hQ hQQ hne B (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) pol edit hEdit
    (pickedEdit_nonneg T r hr mark dim U₀ π Q α) hPol R
    (pickedRootData_compatible Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab)
    (amplified_relName_add T r hr mark dim U₀ π) hLit a

theorem picked_marker_survives
    (hMark : ∀ᶠ i in (Ω : Filter ℕ), 1/8 ≤ markerAt (Q i)
      (HaltingGroupWitness.value ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (markerWord (T i) r hr (mark i)))) :
    ((R).root (i0 r hr) (.inr (.inr ())) (HaltingLCSExtendGerm.cls (Ω : Filter ℕ) (fun n => V2 (T n))
      (actualMarkedCoeff T mark))).toMul ≠ 1 :=
  true_marked_root_survives Ω T r hr dd Q hQ hQQ hne B (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) pol edit hEdit hPol R
    (pickedRootData_compatible Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab) mark hMark

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.pickedPolar_edit
#print axioms HaltingLCS.QuadraticSelected.pickedEdit_null

#print axioms HaltingLCS.QuadraticSelected.pickedPermutation_null

#print axioms HaltingLCS.QuadraticSelected.pickedRootData
#print axioms HaltingLCS.QuadraticSelected.pickedBinaryHom

#print axioms HaltingLCS.QuadraticSelected.picked_relator_killed
#print axioms HaltingLCS.QuadraticSelected.picked_marker_survives
