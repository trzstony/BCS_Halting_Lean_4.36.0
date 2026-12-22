import NativeFinitePresentationAlphabet
import NativeRuntimePresentationDefect

/-! The verifier emits raw names. The finite presentation uses only
those names, and restricts or extends assignments along the inclusion.
The rational law is still on the original ordered occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace HaltingLCS.NativeFinitePresentationAlphabet

open Matrix Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (value)
open SlofstraSixRows (hsDistance)
open NativeBasisParametricJoint (rename value_rename_joint)
open NativeCodeWeightedJoin (EncodedInput renameWord)
open scoped BigOperators

noncomputable section

variable {A : Type} (x : EncodedInput A)

theorem finite_assignment {G : Type} [Group G] (u : A → G)
    (hr : ∀ r ∈ x.1, value u r.1 = 1) (hm : value u x.2 ≠ 1) :
    (∀ r ∈ liftRows x, value (u ∘ Subtype.val) r.1 = 1) ∧
      value (u ∘ Subtype.val) (liftMarker x) ≠ 1 := by
  constructor
  · intro r hr'
    have hk : NativeCodeWeightedJoin.renameRow Subtype.val r ∈ x.1 := by
      rw [← liftRows_restore x]
      exact List.mem_map_of_mem (f := NativeCodeWeightedJoin.renameRow Subtype.val) hr'
    have hva : value u (rename Subtype.val r.1) = 1 := hr _ hk
    rwa [value_rename_joint] at hva
  · have hmk : rename Subtype.val (liftMarker x) = x.2 := liftMarker_restore x
    rwa [← hmk,value_rename_joint] at hm

private theorem extend_assignment {G : Type} [Group G] (u : Alphabet x → G) :
    ∃ f : A → G, f ∘ Subtype.val = u := by
  classical
  let f : A → G := fun a => if ha : a ∈ supportNames x then u ⟨a,ha⟩ else 1
  refine ⟨f,?_⟩
  funext a
  exact dite_eq_left a.property

theorem finite_defect {δ : ℝ} {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (h : ∀ u : A → unitary (Matrix D D ℂ),
      1/2 ≤ hsDistance (value u x.2) 1 →
      δ ≤ ∑ i : Fin x.1.length, (NativeCodeWeightedJoin.value (x.1.get i) : ℝ) *
        hsDistance (value u (x.1.get i).1) 1 ^ 2)
    (u : Alphabet x → unitary (Matrix D D ℂ)) (hu : 1/2 ≤ hsDistance (value u (liftMarker x)) 1) :
    δ ≤ ∑ i : Fin (liftRows x).length,
      (NativeCodeWeightedJoin.value ((liftRows x).get i) : ℝ) *
        hsDistance (value u ((liftRows x).get i).1) 1 ^ 2 := by
  obtain ⟨f,hf⟩ := extend_assignment x u
  have hmk : rename Subtype.val (liftMarker x) = x.2 := liftMarker_restore x
  have hfu : 1/2 ≤ hsDistance (value f x.2) 1 := by
    rw [← hmk, value_rename_joint,hf]
    exact hu
  let e : Fin (liftRows x).length ≃ Fin x.1.length := finCongr (liftRows_length x)
  refine (h f hfu).trans_eq (Fintype.sum_equiv e.symm _ _ ?_)
  intro j
  let i := e.symm j
  have hj : e i = j := e.apply_symm_apply j
  have hrow := (liftRows_at x i).trans (congrArg x.1.get hj)
  change NativeCodeWeightedJoin.renameRow Subtype.val ((liftRows x).get i) = x.1.get j at hrow
  rw [← hrow]
  change (NativeCodeWeightedJoin.value ((liftRows x).get i) : ℝ) *
    hsDistance (value f (rename Subtype.val ((liftRows x).get i).1)) 1 ^ 2 = _
  rw [value_rename_joint,hf]

end
end HaltingLCS.NativeFinitePresentationAlphabet

#print axioms HaltingLCS.NativeFinitePresentationAlphabet.finite_assignment
#print axioms HaltingLCS.NativeFinitePresentationAlphabet.finite_defect
