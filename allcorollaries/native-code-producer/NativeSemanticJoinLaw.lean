import NativeGeneralLawBundle

/-! The normalized executable join has the same expectation as the
typed joint ticket law when its literal and code components do, while
retaining every occurrence in the emitted list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.LiteralTests (Root joinedWeight supportedWeight)
open HaltingLCS.NativeBasisParametricFive (Trial weight)
open HaltingLCS.NativeCodeWeightedJoin (Rows expect assemble)
open scoped BigOperators

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T r hr marks)
local notation "D" => A.registry
local notation "B" => A.bases

theorem jointExpectation_components (cost : Word (JointName D) → ℚ) :
    (∑ a : JointTicket D B, jointWeight D B A.rational a * cost (jointWord D B A.literal a)) =
      (∑ a : Trial B r hr, weight B r hr a *
        cost (jointWord D B A.literal (.inl a))) / 2 +
      (∑ q : Root r hr, ∑ w : CodeWord D q, additiveWeight D A.rational q w *
        cost (codeWord D q w)) / (2 * Fintype.card (Root r hr)) := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sigma,jointWeight,joinedWeight,jointWord,div_mul_eq_mul_div,Finset.sum_div]

variable (input : HaltingLCS.NativeCodeWeightedJoin.Input (JointName A.registry))
variable (roots : Fin input.2.1.length ≃ Root r hr)
variable (hLit : ∀ cost : Word (JointName A.registry) → ℚ,
  expect cost input.1 = ∑ a : Trial A.bases r hr, weight A.bases r hr a *
    cost (jointWord A.registry A.bases A.literal (.inl a)))
variable (hCode : ∀ (i : Fin input.2.1.length) (cost : Word (JointName A.registry) → ℚ),
  (expect cost (input.2.1.get i).1 + expect cost (input.2.1.get i).2) / 2 =
    ∑ w : CodeWord A.registry (roots i), additiveWeight A.registry A.rational (roots i) w *
      cost (codeWord A.registry (roots i) w))

include roots hLit hCode in
theorem exactJoinedExpectation (cost : Word (JointName D) → ℚ) :
    expect cost (assemble input).1 =
      ∑ a : JointTicket D B, jointWeight D B A.rational a * cost (jointWord D B A.literal a) := by
  rw [HaltingLCS.NativeCodeWeightedJoin.assemble_expect,jointExpectation_components,hLit]
  have hn : input.2.1.length = Fintype.card (Root r hr) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr roots
  let term (a : HaltingLCS.NativeCodeWeightedJoin.RootLaws (JointName D)) :=
    expect cost a.1 / (4 * input.2.1.length : ℕ) + expect cost a.2 / (4 * input.2.1.length : ℕ)
  have he : (input.2.1.map term).sum = ∑ i : Fin input.2.1.length, term (input.2.1.get i) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map input.2.1 term).symm
  rw [he]
  have hf (i : Fin input.2.1.length) :
      term (input.2.1.get i) =
        (∑ w : CodeWord D (roots i), additiveWeight D A.rational (roots i) w *
          cost (codeWord D (roots i) w)) / (2 * Fintype.card (Root r hr)) := by
    rw [← hCode i]
    dsimp only [term]
    simp only [Nat.cast_mul,Nat.cast_ofNat, hn]
    ring
  let f (q : Root r hr) : ℚ :=
    ∑ w : CodeWord D q, additiveWeight D A.rational q w * cost (codeWord D q w)
  have hs : (∑ i : Fin input.2.1.length, f (roots i)) = ∑ q : Root r hr, f q :=
    Fintype.sum_equiv roots (fun i => f (roots i)) f (fun _ => rfl)
  simp only [hf, ← Finset.sum_div]
  exact congrArg (fun u : ℚ =>
    (∑ a : Trial B r hr, weight B r hr a * cost (jointWord D B A.literal (.inl a))) / 2 +
      u / (2 * Fintype.card (Root r hr))) hs

def fromJoinedRowPacket
    (hPos : ∀ i : Fin (assemble input).1.length,
      0 < HaltingLCS.NativeCodeWeightedJoin.value ((assemble input).1.get i))
    (hCover : ∀ i : Fin (assemble input).1.length,
      ((assemble input).1.get i).1 ∈ Set.range (jointWord D B A.literal)) :
    NativeOccurrencePacket A :=
  packedOccurrencePacket A (assemble input).1 hPos hCover (fun a => by
    classical
    rw [exactJoinedExpectation A input roots hLit hCode]
    unfold wordIndicator supportMass supportedWeight
    simp only [mul_ite,mul_one,mul_zero]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : jointWord D B A.literal x = a.val
    · simp only [ite_eq_left hx]
    · simp only [ite_eq_right hx])

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.exactJoinedExpectation
#print axioms HaltingLCS.NativeBasisParametricJoint.fromJoinedRowPacket
