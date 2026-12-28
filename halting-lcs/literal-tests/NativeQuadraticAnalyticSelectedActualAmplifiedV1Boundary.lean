import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedWalk
import ActualGermAmbientControls
import NativeQuadraticAnalyticSelectedActualMeanSelectedControls
import NativeQuadraticAnalyticSelectedActualV1BoundaryCore
import NativeQuadraticAnalyticSelectedActualSelectedBlockCenter

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Every literal degree-two root on the existing selected projection
is controlled by either the original H mixed leakage or the relative
boundary of the actual P walk. The cut is not selected again. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests

open Filter Matrix Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.CenterWalk HaltingLCS.ActualSelectedBlock
open HaltingLCS.DetectingSupport HaltingLCSExtendSplits
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized
open WeightedAlmostErgodic
open ALTModelCenterAtoms HaltingLCS.AuxiliaryGap.GermALTCenterPartition
open ParabolicFromExtension (color)
open HaltingLCSCornerBoundary BaseRestrictionGap
open scoped BigOperators Topology Matrix.Norms.Frobenius

noncomputable section
local instance : Fintype {a : Fin 3 × Fin 3 // a.1 ≠ a.2} := MatrixMachineWitness.offDiagonalFintype 3

theorem allowed_pair_in_P_or_H {r : ℕ} {hr : 4 < r} (q : Root r hr) :
    (color q.val.1 = 0 ∧ color q.val.2 = 0) ∨
      GermRootCoordinates.HPair q.val.1 q.val.2 := by
  obtain ⟨⟨a,b⟩,hne,hle⟩ := q
  change blockRank a ≤ blockRank b at hle
  change (color a = 0 ∧ color b = 0) ∨ GermRootCoordinates.HPair a b
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
    simp [blockRank, GermRootCoordinates.HPair, color] at hle ⊢
  exact (hne (congrArg (fun x : Unit => Sum.inr (Sum.inr x)) (Subsingleton.elim a b))).elim

variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr) (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) (Ω : Filter ℕ) (𝓝 0))

local instance (i : ℕ) : Fintype (V1 (T i)) := actualFirstSpaceFintype T i
local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)
local notation "aNeed" => actualAmplificationNeed T
local notation "aDim" => dimensions dim aNeed
local notation "aApprox" => firstApprox Ω T r hr mark dim U₀ π hd hMean
local notation "mix" => actualMixedRoot dim aNeed (GermRootCoordinates.family aApprox)
local notation "walk" => actualAmplifiedFirstWalk Ω T r hr mark dim U₀ π hd hMean
local notation "aAssign" => actualAmplifiedAssignment T r hr mark dim aNeed U₀ π
local notation "AM" i => Matrix (Fin (aDim i)) (Fin (aDim i)) ℂ

def amplifiedV1Root (i : ℕ) (q : Root r hr) (a : V1 (T i)) : unitary (AM i) :=
  aAssign i (.root q.val.1 q.val.2 q.property (firstInclude (T i) a).val)

theorem amplified_v1_root_literal (i : ℕ) (q : Root r hr) (a : V1 (T i)) :
    amplifiedV1Root T r hr mark dim U₀ π i q a =
      ampAt dim aNeed i (rootValue (T i) r hr (π i) q (firstInclude (T i) a)) := by
  rw [amplifiedV1Root, actualAmplifiedAssignment, amplified_decoded_names, Function.comp_apply,
    decodedName_root]

set_option maxHeartbeats 500000 in
theorem amplified_v1_root_P (i : ℕ) (q : Root r hr) (a : V1 (T i))
    (h : color q.val.1 = 0 ∧ color q.val.2 = 0) :
    let p : GermFirstBlock.FirstPairs r :=
      ⟨(⟨q.val.1,h.1⟩,⟨q.val.2,h.2⟩),fun he => q.property.1 (congrArg Subtype.val he)⟩
    walk i (p,a) = amplifiedV1Root T r hr mark dim U₀ π i q a := by
  intro p
  rw [amplified_v1_root_literal]
  change ampAt dim aNeed i
      (indexedAddRoot T r hr dim π i q.val.1 q.val.2 (firstInclude (T i) a)).toMul = _
  rw [indexedAddRoot_eq T r hr dim π i q]

set_option maxHeartbeats 500000 in
theorem amplified_v1_root_H (i : ℕ) (q : Root r hr) (a : V1 (T i))
    (h : GermRootCoordinates.HPair q.val.1 q.val.2) :
    let p : GermRootCoordinates.Pairs r := ⟨q.val,q.property.1,h⟩
    mix i (.inr p,a) = amplifiedV1Root T r hr mark dim U₀ π i q a := by
  intro p
  rw [amplified_v1_root_literal]
  change ampAt dim aNeed i
      (indexedAddRoot T r hr dim π i q.val.1 q.val.2 (firstInclude (T i) a)).toMul = _
  rw [indexedAddRoot_eq T r hr dim π i q]


local notation "KK" => Seed ⊕ GermRootCoordinates.Pairs r
local notation "PP" => GermFirstBlock.FirstPairs r

set_option maxHeartbeats 500000 in
theorem actual_mixed_kind_is_additive_or_auxiliary (i : ℕ) (k : KK) :
    (∃ F : V1 (T i) →+ Additive (unitary (AM i)), ∀ a, mix i (k,a) = (F a).toMul) ∨
      (∃ W : unitary (AM i), ∀ a, mix i (k,a) = W) := by
  rcases k with k | k
  · exact Or.inr ⟨auxiliaryTuple dim aNeed k i, fun _ => rfl⟩
  · exact Or.inl
      ⟨(ampAt dim aNeed i).toAdditive.comp (GermRootCoordinates.family aApprox k i), fun _ => rfl⟩

set_option maxHeartbeats 850000 in
theorem actual_amplified_v1_boundary_sq
    {J : Type} [Fintype J] [DecidableEq J] (i : ℕ) (A : Atoms J (Fin (aDim i)))
    (B : J → Bool) (hB : 0 < (cutProj A B).trace.re) (q : Root r hr) (a : V1 (T i)) :
    let Q := cutProj A B
    HaltingLCSCornerBoundary.boundary Q ‖Q‖ (amplifiedV1Root T r hr mark dim U₀ π i q a) ^ 2 ≤
      (2 * Fintype.card KK : ℝ) * localLeakage (mix i) Q +
      (8 * Fintype.card PP : ℝ) *
        (WeightedCutBoundary.boundary (w A (walk i)) B / cutMass (μ A) B) := by
  intro Q
  let _ : Nonempty (Fin (aDim i)) := ⟨⟨0,amplified_dim_pos (D := fun i => V1 (T i)) hd i⟩⟩
  let _ : Nonempty PP := GermFirstBlock.firstPairs_nonempty hr
  have hMass : 0 ≤ cutMass (μ A) B := by
    rw [CenterPolarFixed.cutMass_normalized]
    exact div_nonneg hB.le (by positivity)
  have hm : 0 ≤ localLeakage (mix i) Q := localLeakage_nonneg _ _
  have hbd : 0 ≤ WeightedCutBoundary.boundary (w A (walk i)) B := by
    unfold WeightedCutBoundary.boundary
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => ite_nonneg (w_nonneg A (walk i) x y) le_rfl
  have hp : 0 ≤ WeightedCutBoundary.boundary (w A (walk i)) B / cutMass (μ A) B :=
    div_nonneg hbd hMass
  rw [← cutEnergy_eq_boundary_sq Q (cutProj_hermitian A B) (cutProj_sq A B)]
  rcases allowed_pair_in_P_or_H q with hh | hh
  · let p : PP := ⟨(⟨q.val.1,hh.1⟩,⟨q.val.2,hh.2⟩),
      fun he => q.property.1 (congrArg Subtype.val he)⟩
    have hExact := amplified_v1_root_P Ω T r hr mark dim U₀ π hd hMean i q a hh
    change walk i (p,a) = _ at hExact
    rw [← hExact]
    have hBound := p_cutEnergy_le_relative_boundary (firstBasis (T i)) A
      (GermFirstBlock.firstRoots aApprox i) B hB p a
    exact hBound.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hm))
  · let p : GermRootCoordinates.Pairs r := ⟨q.val,q.property.1,hh⟩
    have hExact := amplified_v1_root_H Ω T r hr mark dim U₀ π hd hMean i q a hh
    change mix i (.inr p,a) = _ at hExact
    rw [← hExact]
    have hBound := mixed_cutEnergy_le_localLeakage (firstBasis (T i))
      (fun k a => mix i (k,a)) Q hB
      (actual_mixed_kind_is_additive_or_auxiliary Ω T r hr mark dim U₀ π hd hMean i) (.inr p,a)
    exact hBound.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hp))


set_option maxHeartbeats 850000 in
/-- Uniform Step 6 boundary on the supplied existing cut at each index.
The concrete live selector supplies these same masks by taking the bits
of its chosen fiber. No choice of another trace corner is made here. -/
theorem actual_selected_v1_uniform
    {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (A : ∀ i, Atoms (J i) (Fin (aDim i))) (B : ∀ i, J i → Bool)
    (hTr : ∀ i, 0 < (cutProj (A i) (B i)).trace.re)
    (hLeak : Tendsto (fun i => localLeakage (mix i) (cutProj (A i) (B i)))
      (Ω : Filter ℕ) (𝓝 0))
    (hExit : Tendsto (fun i => WeightedCutBoundary.boundary (w (A i) (walk i)) (B i) /
      cutMass (μ (A i)) (B i)) (Ω : Filter ℕ) (𝓝 0)) :
    ∃ α : ℕ → ℝ, Tendsto α (Ω : Filter ℕ) (𝓝 0) ∧ (∀ i, 0 ≤ α i) ∧
      ∀ i (q : Root r hr) (a : V1 (T i)),
        let Q := cutProj (A i) (B i)
        HaltingLCSCornerBoundary.boundary Q ‖Q‖
          (aAssign i (.root q.val.1 q.val.2 q.property (firstInclude (T i) a).val)) ≤ α i := by
  let Q (i : ℕ) := cutProj (A i) (B i)
  let L (i : ℕ) := localLeakage (mix i) (Q i)
  let R (i : ℕ) := WeightedCutBoundary.boundary (w (A i) (walk i)) (B i) / cutMass (μ (A i)) (B i)
  let α (i : ℕ) := Real.sqrt ((2 * Fintype.card KK : ℝ) * L i + (8 * Fintype.card PP : ℝ) * R i)
  refine ⟨α, first_boundary_budget_tendsto _ _ L R hLeak hExit, fun _ => Real.sqrt_nonneg _, ?_⟩
  intro i q a
  apply Real.le_sqrt_of_sq_le
  change HaltingLCSCornerBoundary.boundary (Q i) ‖Q i‖
    (amplifiedV1Root T r hr mark dim U₀ π i q a) ^ 2 ≤ _
  exact actual_amplified_v1_boundary_sq Ω T r hr mark dim U₀ π hd hMean i
    (A i) (B i) (hTr i) q a


end
end HaltingLCS.QuadraticSelected
