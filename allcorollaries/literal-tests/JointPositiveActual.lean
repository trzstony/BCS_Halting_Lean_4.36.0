import JointPositive
import RegistryPMF

set_option autoImplicit false
open scoped BigOperators

/-! Reindex each actual literal occurrence in the exact finite root
registry, with no extra public coefficient symbols. -/
namespace HaltingLCS.LiteralTests

open Turing
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NormalizedTiling HaltingLCS.DetectingSupport
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingGroupWitness
open CVY.Weighted (HasRationalMass)

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))

def actualRegistry : PairRegistry T r hr where
  width q := Fintype.card (Label T r hr mark q)
  label q := ⟨coefficientLabel T r hr mark q ∘ registryIndex T r hr mark q,
    (coefficientLabel_injective T r hr mark q).comp (registryIndex T r hr mark q).injective⟩
  law q := registryPMF T r hr mark q

theorem actualRegistry_rational (q : Root r hr) :
    HasRationalMass ((actualRegistry T r hr mark).law q) :=
  registryPMF_rational T r hr mark q

def publicRoot (q : Root r hr) (a : Label T r hr mark q) :
    PublicName (actualRegistry T r hr mark) :=
  .inr ⟨q, (registryIndex T r hr mark q).symm a⟩

theorem publicRoot_interpret (q : Root r hr) (a : Label T r hr mark q) :
    publicInterpret (actualRegistry T r hr mark) (publicRoot T r hr mark q a) =
      registryRoot T r hr mark q a := by
  change Name.root q.val.1 q.val.2 q.property
    (coefficientLabel T r hr mark q ((registryIndex T r hr mark q)
      ((registryIndex T r hr mark q).symm a))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

def reindexLiteralLetter (s : ActualSeed T r hr) (l : Names T r hr × Bool)
    (hl : l ∈ wordFor T r hr s) : PublicName (actualRegistry T r hr mark) × Bool := by
  rcases l with ⟨name,b⟩
  cases name with
  | binary g => exact (.inl g, b)
  | root i j hij a =>
    let q : Root r hr := ⟨(i,j),hij⟩
    exact (publicRoot T r hr mark q ⟨a, root_mem_labels T r hr mark q s a b hl⟩, b)

theorem reindexLiteralLetter_interpret (s : ActualSeed T r hr) (l : Names T r hr × Bool)
    (hl : l ∈ wordFor T r hr s) :
    (publicInterpret (actualRegistry T r hr mark) (reindexLiteralLetter T r hr mark s l hl).1,
      (reindexLiteralLetter T r hr mark s l hl).2) = l := by
  rcases l with ⟨name,b⟩
  cases name with
  | binary g => rfl
  | root i j hij a =>
    change (publicInterpret (actualRegistry T r hr mark)
      (publicRoot T r hr mark ⟨(i,j),hij⟩ _), b) = _
    rw [publicRoot_interpret]
    rfl

def actualLiteral (s : ActualSeed T r hr) : Word (PublicName (actualRegistry T r hr mark)) :=
  (wordFor T r hr s).attach.map (fun l => reindexLiteralLetter T r hr mark s l.val l.property)

theorem actualLiteral_interpret (s : ActualSeed T r hr) :
    rename (publicInterpret (actualRegistry T r hr mark)) (actualLiteral T r hr mark s) =
      wordFor T r hr s := by
  rw [rename, actualLiteral, List.map_map]
  have h : ((fun l : PublicName (actualRegistry T r hr mark) × Bool =>
      (publicInterpret (actualRegistry T r hr mark) l.1,l.2)) ∘
      (fun l : {x // x ∈ wordFor T r hr s} =>
        reindexLiteralLetter T r hr mark s l.val l.property)) = Subtype.val := by
    funext l
    exact reindexLiteralLetter_interpret T r hr mark s l.val l.property
  rw [h]
  simpa only [id_eq, List.map_id] using (List.attach_map_val (l := wordFor T r hr s) (f := id))

def markerPair (r : ℕ) (hr : 4 < r) : Root r hr :=
  ⟨(i0 r hr, .inr (.inr ())), by
    refine ⟨by simp [i0], ?_⟩
    change 0 ≤ 2
    decide⟩

def actualPublicMarker : Word (PublicName (actualRegistry T r hr mark)) :=
  [(publicRoot T r hr mark (markerPair r hr) ⟨(literalMarker mark).val,
    marker_mem_labels T r hr mark (markerPair r hr) rfl⟩, false)]

theorem actualPublicMarker_interpret :
    rename (publicInterpret (actualRegistry T r hr mark)) (actualPublicMarker T r hr mark) =
      markerWord T r hr mark := by
  unfold rename actualPublicMarker
  rw [List.map_cons, publicRoot_interpret]
  rfl

def actualJointWord : JointTicket (actualRegistry T r hr mark) →
    Word (JointName (actualRegistry T r hr mark)) :=
  jointWord (actualRegistry T r hr mark) (actualLiteral T r hr mark)

def actualJointMarker : Word (JointName (actualRegistry T r hr mark)) :=
  rename Sum.inl (actualPublicMarker T r hr mark)

theorem actualJointWord_length (a : JointTicket (actualRegistry T r hr mark)) :
    (actualJointWord T r hr mark a).length ≤ 5 :=
  jointWord_length (actualRegistry T r hr mark) (actualLiteral T r hr mark)
    (actualLiteral_interpret T r hr mark) a

theorem actualJointMarker_length : (actualJointMarker T r hr mark).length = 1 := rfl

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
  [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- Halting gives the same finite witness for the positivity endpoint
of the fully reindexed literal-plus-code presentation. -/
theorem halts_actual_joint_model (M : TM0.Machine Γ Λ) (input : List Γ)
    (halts : (TM0.eval M input).Dom) :
    let T := compiledTiles M input
    let mark := compiledMarks M input
    let D := actualRegistry T r hr mark
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : JointName D → G),
      (∀ a : JointTicket D, value f (actualJointWord T r hr mark a) = 1) ∧
        value f (actualJointMarker T r hr mark) ≠ 1 := by
  dsimp only
  exact halts_finite_joint_model M input halts (actualRegistry _ r hr _)
    (actualLiteral _ r hr _) (actualPublicMarker _ r hr _)
    (actualLiteral_interpret _ r hr _) (actualPublicMarker_interpret _ r hr _)

end
end HaltingLCS.LiteralTests
