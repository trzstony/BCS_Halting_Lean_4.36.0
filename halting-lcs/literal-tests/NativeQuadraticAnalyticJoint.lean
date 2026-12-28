import NativeQuadraticAnalyticFive
import NativeStableRootCode
import Papers.LowTotalDegree.BCSHalting.HaltingLCSFiniteMatrixRoots
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodePresentation

set_option autoImplicit false
open scoped BigOperators

/-! Literal root and binary table letters share the public alphabet with
the designated symbols of the exact Section 3 tests. Proof-only letters
remain tagged by their root pair, even when they evaluate identically. -/
namespace HaltingLCS.NativeQuadraticAnalytic

open Matrix
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable
open HaltingLCSFiniteMatrixRoots HaltingGroupWitness
open CVYBase (Binary)
open HaltingLCSCodeNamedPresentation (generatorLabel)

noncomputable section

structure PairRegistry (A : Type) (r : ℕ) (hr : 4 < r) where
  dim : ℕ
  coefficientCoordinates : V2 A ≃ₗ[ZMod 2] Binary dim
  width : Root r hr → ℕ
  label : (q : Root r hr) → Fin (width q) ↪ V2 A
  law : (q : Root r hr) → PMF (Fin (width q))
  presentation : (q : Root r hr) →
      HaltingLCS.NativeStableRootCode.Model (fun i => coefficientCoordinates (label q i)) (law q) :=
    fun q => HaltingLCS.NativeStableRootCode.standard (fun i => coefficientCoordinates (label q i)) (law q)

variable {A : Type} {r : ℕ} {hr : 4 < r} (D : PairRegistry A r hr)

abbrev Coeff (A : Type) := BinaryAlgebra A

def codeVector (q : Root r hr) (i : Fin (D.width q)) : Binary D.dim :=
  D.coefficientCoordinates (D.label q i)

theorem codeVector_injective (q : Root r hr) : Function.Injective (codeVector D q) :=
  (D.coefficientCoordinates).injective.comp (D.label q).injective

abbrev CodeGen (q : Root r hr) := (D.presentation q).Gen

def codeDesignated (q : Root r hr) (i : Fin (D.width q)) : CodeGen D q :=
  (D.presentation q).designated i

def proofOnly (q : Root r hr) (s : CodeGen D q) : Prop :=
  ¬ ∃ i, codeDesignated D q i = s

abbrev PublicName := Table r ⊕ (Σ q : Root r hr, Fin (D.width q))
abbrev JointName := PublicName D ⊕ (Σ q : Root r hr, { s : CodeGen D q // proofOnly D q s })

instance : Fintype (JointName D) := by
  classical
  letI (q : Root r hr) : Fintype (CodeGen D q) := (D.presentation q).finiteGen
  letI : Fintype (Σ q : Root r hr, {s : CodeGen D q // proofOnly D q s}) :=
    Sigma.instFintype
  exact inferInstanceAs (Fintype (PublicName D ⊕ (Σ q : Root r hr, {s : CodeGen D q // proofOnly D q s})))

def publicInterpret : PublicName D → RawName (A := A) r hr
  | .inl g => .binary g
  | .inr ⟨q, j⟩ => .root q.val.1 q.val.2 q.property (D.label q j).val

def auxiliaryInterpret (q : Root r hr) (s : CodeGen D q) : RawName (A := A) r hr :=
  .root q.val.1 q.val.2 q.property ((D.coefficientCoordinates).symm
    ((D.presentation q).label s)).val

def jointInterpret : JointName D → RawName (A := A) r hr
  | .inl s => publicInterpret D s
  | .inr ⟨q, s⟩ => auxiliaryInterpret D q s.val

theorem auxiliaryInterpret_designated (q : Root r hr) (j : Fin (D.width q)) :
    auxiliaryInterpret D q (codeDesignated D q j) = publicInterpret D (.inr ⟨q,j⟩) := by
  unfold auxiliaryInterpret codeDesignated publicInterpret
  rw [(D.presentation q).designated_label]
  simp

theorem codeDesignated_injective (q : Root r hr) : Function.Injective (codeDesignated D q) := by
  exact HaltingLCS.NativeStableRootCode.designated_injective (D.presentation q) (codeVector_injective D q)

def codeName (q : Root r hr) (s : CodeGen D q) : JointName D := by
  classical
  exact if h : ∃ i, codeDesignated D q i = s then
    .inl (.inr ⟨q, h.choose⟩) else .inr ⟨q, ⟨s, h⟩⟩

theorem codeName_designated (q : Root r hr) (j : Fin (D.width q)) :
    codeName D q (codeDesignated D q j) = .inl (.inr ⟨q,j⟩) := by
  classical
  have hh : ∃ i, codeDesignated D q i = codeDesignated D q j := ⟨j,rfl⟩
  rw [codeName, dite_eq_left hh]
  rw [codeDesignated_injective D q hh.choose_spec]

theorem codeName_auxiliary (q : Root r hr) (s : CodeGen D q) (hs : proofOnly D q s) :
    codeName D q s = .inr ⟨q, ⟨s, hs⟩⟩ := by
  classical
  rw [codeName, dite_eq_right hs]

theorem jointInterpret_codeName (q : Root r hr) (s : CodeGen D q) :
    jointInterpret D (codeName D q s) = auxiliaryInterpret D q s := by
  classical
  by_cases h : ∃ i, codeDesignated D q i = s
  · obtain ⟨i,rfl⟩ := h
    rw [codeName_designated, auxiliaryInterpret_designated]
    rfl
  · rw [codeName_auxiliary D q s h]
    rfl

def rename {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  w.map fun l => (f l.1, l.2)

theorem value_rename_joint {X Y G : Type} [Group G]
    (f : X → Y) (u : Y → G) (w : Word X) :
    value u (rename f w) = value (u ∘ f) w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rcases l with ⟨a,b⟩
    simp only [rename, List.map_cons] at *
    rw [value_cons, ih, value_cons]
    rfl

theorem value_eq_cvy_eval {X G : Type} [Group G] (u : X → G) (w : Word X) :
    value u w = CVYFullWordWalk.eval u w := rfl

variable {B : Type} [Ring B] [Algebra (ZMod 2) B]

/-- The additive homomorphism used for every auxiliary generator at one
fixed root pair. The coefficient basis is the same one used for the code. -/
def pairHom (φ : Coeff A →+* B) (q : Root r hr) :
    Multiplicative (Binary D.dim) →* (Matrix (Index r) (Index r) B)ˣ where
  toFun a := coeffRoot φ q.val.1 q.val.2 q.property.1
    ((D.coefficientCoordinates).symm a.toAdd).val
  map_one' := by
    change coeffRoot φ q.val.1 q.val.2 q.property.1
      ((D.coefficientCoordinates).symm 0).val = _
    rw [map_zero]
    exact coeffRoot_relator φ q.property.1 0 (map_zero φ)
  map_mul' x y := by
    change coeffRoot φ q.val.1 q.val.2 q.property.1
      ((D.coefficientCoordinates).symm (x.toAdd + y.toAdd)).val = _
    rw [map_add]
    exact coeffRoot_add φ q.property.1 _ _

def jointAssignment (φ : Coeff A →+* B) : JointName D → (Matrix (Index r) (Index r) B)ˣ :=
  evalName φ ∘ jointInterpret D

abbrev CodeWord (q : Root r hr) :=
  (D.presentation q).relatorLaw.support

instance jointCodeWordFintype (q : Root r hr) : Fintype (CodeWord D q) :=
  (D.presentation q).finiteLaw.fintype

def codeWord (q : Root r hr) (w : CodeWord D q) : Word (JointName D) :=
  rename (codeName D q) w.val

theorem codeWord_length (q : Root r hr) (w : CodeWord D q) :
    (codeWord D q w).length ≤ 4 := by
  simpa [codeWord, rename] using
    (D.presentation q).relator_length w.val w.property

theorem codeWord_value (φ : Coeff A →+* B) (q : Root r hr) (w : CodeWord D q) :
    value (jointAssignment D φ) (codeWord D q w) = 1 := by
  rw [codeWord, value_rename_joint, value_eq_cvy_eval]
  have he : jointAssignment D φ ∘ codeName D q =
      fun s => pairHom D φ q (Multiplicative.ofAdd
        ((D.presentation q).label s)) := by
    funext s
    change evalName φ (jointInterpret D (codeName D q s)) = _
    rw [jointInterpret_codeName]
    rfl
  rw [he]
  exact (D.presentation q).honest
    (pairHom D φ q) w.val w.property


variable {R : Rel A} (b : Bases A R)
abbrev JointTicket := Trial b r hr ⊕ (Σ q : Root r hr, CodeWord D q)
instance jointTicketFintype : Fintype (JointTicket D b) := inferInstance

def jointWord (literal : Trial b r hr → Word (PublicName D)) :
    JointTicket D b → Word (JointName D)
  | .inl a => rename Sum.inl (literal a)
  | .inr ⟨q, w⟩ => codeWord D q w

theorem jointWord_length (literal : Trial b r hr → Word (PublicName D))
    (hl : ∀ a, rename (publicInterpret D) (literal a) = word b r hr a)
    (a : JointTicket D b) : (jointWord D b literal a).length ≤ 5 := by
  rcases a with a | ⟨q,w⟩
  · have h := congrArg List.length (hl a)
    simp only [rename, List.length_map] at h
    simpa only [jointWord, rename, List.length_map, h] using word_length b r hr a
  · exact (codeWord_length D q w).trans (by decide)

theorem jointWord_value (φ : Coeff A →+* B)
    (hφ : ∀ a ∈ relationSet (R := R), φ a = 0)
    (literal : Trial b r hr → Word (PublicName D))
    (hl : ∀ a, rename (publicInterpret D) (literal a) = word b r hr a)
    (a : JointTicket D b) : value (jointAssignment D φ) (jointWord D b literal a) = 1 := by
  rcases a with a | ⟨q,w⟩
  · change value (jointAssignment D φ) (rename Sum.inl (literal a)) = _
    rw [value_rename_joint]
    change value (evalName φ ∘ publicInterpret D) (literal a) = _
    rw [← value_rename_joint, hl a]
    exact tested_value φ hφ (word_tested b r hr a)
  · exact codeWord_value D φ q w

theorem finite_joint_model [Finite B] (φ : Coeff A →+* B)
    (hφ : ∀ a ∈ relationSet (R := R), φ a = 0)
    (literal : Trial b r hr → Word (PublicName D))
    (hl : ∀ a, rename (publicInterpret D) (literal a) = word b r hr a)
    (W : Word (PublicName D)) (q : Root r hr) (mark : V1 A)
    (hW : rename (publicInterpret D) W = relWord q.val.1 q.val.2 q.property mark.val)
    (hm : φ mark.val ≠ 0) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : JointName D → G),
      (∀ a : JointTicket D b, value f (jointWord D b literal a) = 1) ∧
        value f (rename Sum.inl W) ≠ 1 := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let hf : Finite (Matrix (Index r) (Index r) B)ˣ :=
    Finite.of_injective Units.val Units.val_injective
  let f := jointAssignment D φ
  refine ⟨_, inferInstance, hf, f, fun a => jointWord_value D b φ hφ literal hl a, ?_⟩
  rw [value_rename_joint]
  change value (evalName φ ∘ publicInterpret D) W ≠ _
  rw [← value_rename_joint, hW]
  exact survives_marker φ _ _ _ _ hm

end
end HaltingLCS.NativeQuadraticAnalytic
#print axioms HaltingLCS.NativeQuadraticAnalytic.jointWord_length
#print axioms HaltingLCS.NativeQuadraticAnalytic.finite_joint_model
