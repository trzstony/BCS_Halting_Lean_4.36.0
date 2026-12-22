import MachineFive
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodePresentation

set_option autoImplicit false
open scoped BigOperators

/-! Literal root and binary table letters share the public alphabet with
the designated symbols of the exact Section 3 tests. Proof-only letters
remain tagged by their root pair, even when they evaluate identically. -/
namespace HaltingLCS.LiteralTests

open Turing Matrix
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NormalizedTiling HaltingLCS.DetectingSupport
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable
open HaltingLCSFiniteMatrixRoots HaltingGroupWitness
open CVYBase (Binary)
open HaltingLCSCodeNamedPresentation (generatorLabel)

noncomputable section

structure PairRegistry (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) where
  width : Root r hr → ℕ
  label : (q : Root r hr) → Fin (width q) ↪ V2 T
  law : (q : Root r hr) → PMF (Fin (width q))

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} (D : PairRegistry T r hr)

local instance finiteTileGenerator : Finite (TilingGenerator T.length) :=
  Finite.of_injective (FourRelatorCompiler.index T) (FourRelatorCompiler.index_injective T)

abbrev Coeff := BinaryAlgebra (TilingGenerator T.length)
abbrev Dim (T : Wang.TileSet) := Module.finrank (ZMod 2) (V2 T)

def coefficientCoordinates (T : Wang.TileSet) : V2 T ≃ₗ[ZMod 2] Binary (Dim T) :=
  (Module.finBasis (ZMod 2) (V2 T)).equivFun

def codeVector (q : Root r hr) (i : Fin (D.width q)) : Binary (Dim T) :=
  coefficientCoordinates T (D.label q i)

theorem codeVector_injective (q : Root r hr) : Function.Injective (codeVector D q) :=
  (coefficientCoordinates T).injective.comp (D.label q).injective

abbrev CodeGen (q : Root r hr) := HaltingLCSCodePresentation.Gen (codeVector D q) (D.law q)

def codeDesignated (q : Root r hr) (i : Fin (D.width q)) : CodeGen D q :=
  HaltingLCSCodePresentation.designated (codeVector D q) (D.law q) i

def proofOnly (q : Root r hr) (s : CodeGen D q) : Prop :=
  ¬ ∃ i, codeDesignated D q i = s

abbrev PublicName := Table r ⊕ (Σ q : Root r hr, Fin (D.width q))
abbrev JointName := PublicName D ⊕ (Σ q : Root r hr, { s : CodeGen D q // proofOnly D q s })

instance : Fintype (JointName D) := by
  classical
  letI (q : Root r hr) : Fintype (CodeGen D q) := by
    change Fintype (HaltingLCSCodeNamedPresentation.Generator
      (HaltingLCSCodePresentation.labels (codeVector D q) (D.law q)))
    infer_instance
  letI : Fintype (Σ q : Root r hr, {s : CodeGen D q // proofOnly D q s}) :=
    Sigma.instFintype
  exact inferInstanceAs (Fintype (PublicName D ⊕ (Σ q : Root r hr, {s : CodeGen D q // proofOnly D q s})))

def publicInterpret : PublicName D → Names T r hr
  | .inl g => .binary g
  | .inr ⟨q, j⟩ => .root q.val.1 q.val.2 q.property (D.label q j).val

def auxiliaryInterpret (q : Root r hr) (s : CodeGen D q) : Names T r hr :=
  .root q.val.1 q.val.2 q.property ((coefficientCoordinates T).symm
    (generatorLabel (HaltingLCSCodePresentation.labels (codeVector D q) (D.law q)) s)).val

def jointInterpret : JointName D → Names T r hr
  | .inl s => publicInterpret D s
  | .inr ⟨q, s⟩ => auxiliaryInterpret D q s.val

theorem auxiliaryInterpret_designated (q : Root r hr) (j : Fin (D.width q)) :
    auxiliaryInterpret D q (codeDesignated D q j) = publicInterpret D (.inr ⟨q,j⟩) := by
  unfold auxiliaryInterpret codeDesignated publicInterpret
  rw [HaltingLCSCodePresentation.designated_label]
  simp [codeVector]

theorem codeDesignated_injective (q : Root r hr) : Function.Injective (codeDesignated D q) := by
  intro i j h
  apply codeVector_injective D q
  simpa [codeDesignated, HaltingLCSCodePresentation.designated_label] using
    congrArg (generatorLabel (HaltingLCSCodePresentation.labels (codeVector D q) (D.law q))) h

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
def pairHom (φ : Coeff (T := T) →+* B) (q : Root r hr) :
    Multiplicative (Binary (Dim T)) →* (Matrix (Index r) (Index r) B)ˣ where
  toFun a := coeffRoot φ q.val.1 q.val.2 q.property.1
    ((coefficientCoordinates T).symm a.toAdd).val
  map_one' := by
    change coeffRoot φ q.val.1 q.val.2 q.property.1
      ((coefficientCoordinates T).symm 0).val = _
    rw [map_zero]
    exact coeffRoot_relator φ q.property.1 0 (map_zero φ)
  map_mul' x y := by
    change coeffRoot φ q.val.1 q.val.2 q.property.1
      ((coefficientCoordinates T).symm (x.toAdd + y.toAdd)).val = _
    rw [map_add]
    exact coeffRoot_add φ q.property.1 _ _

def jointAssignment (φ : Coeff (T := T) →+* B) : JointName D → (Matrix (Index r) (Index r) B)ˣ :=
  evalName φ ∘ jointInterpret D

abbrev CodeWord (q : Root r hr) :=
  (HaltingLCSCodePresentation.relatorLaw (codeVector D q) (D.law q)).support

instance jointCodeWordFintype (q : Root r hr) : Fintype (CodeWord D q) :=
  (HaltingLCSCodePresentation.relatorLaw_finite (codeVector D q) (D.law q)).fintype

def codeWord (q : Root r hr) (w : CodeWord D q) : Word (JointName D) :=
  rename (codeName D q) w.val

theorem codeWord_length (q : Root r hr) (w : CodeWord D q) :
    (codeWord D q w).length ≤ 4 := by
  simpa [codeWord, rename] using
    HaltingLCSCodePresentation.relator_length (codeVector D q) (D.law q) w.val w.property

theorem codeWord_value (φ : Coeff (T := T) →+* B) (q : Root r hr) (w : CodeWord D q) :
    value (jointAssignment D φ) (codeWord D q w) = 1 := by
  rw [codeWord, value_rename_joint, value_eq_cvy_eval]
  have he : jointAssignment D φ ∘ codeName D q =
      fun s => pairHom φ q (Multiplicative.ofAdd
        (generatorLabel (HaltingLCSCodePresentation.labels (codeVector D q) (D.law q)) s)) := by
    funext s
    change evalName φ (jointInterpret D (codeName D q s)) = _
    rw [jointInterpret_codeName]
    rfl
  rw [he]
  exact HaltingLCSCodePresentation.honest_homomorphism (codeVector D q) (D.law q)
    (pairHom φ q) w.val w.property

abbrev JointTicket := ActualSeed T r hr ⊕ (Σ q : Root r hr, CodeWord D q)

instance jointTicketFintype : Fintype (JointTicket D) := inferInstance

def jointWord (literal : ActualSeed T r hr → Word (PublicName D)) :
    JointTicket D → Word (JointName D)
  | .inl a => rename Sum.inl (literal a)
  | .inr ⟨q, w⟩ => codeWord D q w

theorem jointWord_length (literal : ActualSeed T r hr → Word (PublicName D))
    (hl : ∀ a, rename (publicInterpret D) (literal a) = wordFor T r hr a)
    (a : JointTicket D) : (jointWord D literal a).length ≤ 5 := by
  rcases a with a | ⟨q,w⟩
  · have h := congrArg List.length (hl a)
    simp only [rename, List.length_map] at h
    simpa [jointWord, rename, h, wordFor] using actualWords_length T r hr a.1 a.2
  · exact (codeWord_length D q w).trans (by decide)

theorem jointWord_value (φ : Coeff (T := T) →+* B)
    (hφ : ∀ a ∈ relationSet T, φ a = 0)
    (literal : ActualSeed T r hr → Word (PublicName D))
    (hl : ∀ a, rename (publicInterpret D) (literal a) = wordFor T r hr a)
    (a : JointTicket D) : value (jointAssignment D φ) (jointWord D literal a) = 1 := by
  rcases a with a | ⟨q,w⟩
  · change value (jointAssignment D φ) (rename Sum.inl (literal a)) = _
    rw [value_rename_joint]
    change value (evalName φ ∘ publicInterpret D) (literal a) = _
    rw [← value_rename_joint, hl a]
    exact tested_value φ hφ (actualWords_tested T r hr a.1 a.2)
  · exact codeWord_value D φ q w

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
  [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- A single finite matrix group simultaneously kills the five literal
families and every positive-support Section 3 word and separates the
unchanged marker. The exact registry instantiation only has to reindex
the literal words and the marker; it contributes no new model premise. -/
theorem halts_finite_joint_model (M : TM0.Machine Γ Λ) (input : List Γ)
    (halts : (TM0.eval M input).Dom)
    (D : PairRegistry (compiledTiles M input) r hr)
    (literal : ActualSeed (compiledTiles M input) r hr → Word (PublicName D))
    (W : Word (PublicName D))
    (hl : ∀ a, rename (publicInterpret D) (literal a) = wordFor (compiledTiles M input) r hr a)
    (hW : rename (publicInterpret D) W =
      markerWord (compiledTiles M input) r hr (compiledMarks M input)) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : JointName D → G),
      (∀ a : JointTicket D, value f (jointWord D literal a) = 1) ∧
        value f (rename Sum.inl W) ≠ 1 := by
  classical
  let T := compiledTiles M input
  obtain ⟨B, hB, hA, hF, φ, hmark, hrel⟩ := (halts_iff_finite_marked_model M input).1 halts
  let _ : Ring B := hB
  let _ : Algebra (ZMod 2) B := hA
  let _ : Finite B := hF
  let ψ := φ.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toAlgHom
  have hψ (a : Coeff (T := T)) (ha : a ∈ relationSet T) : ψ a = 0 := by
    obtain ⟨s, rfl⟩ := ha
    exact kills_literal_span T φ hrel s.val s.property
  have hm : ψ (literalMarker (compiledMarks M input)).val ≠ 0 := by
    change φ (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
      ((literalMarker (compiledMarks M input)).val)) ≠ 0
    rw [literal_marker_value]
    exact hmark
  let _ : Fintype B := Fintype.ofFinite B
  have hf : Finite (Matrix (Index r) (Index r) B)ˣ :=
    Finite.of_injective Units.val Units.val_injective
  let f := jointAssignment D ψ.toRingHom
  refine ⟨_, inferInstance, hf, f, fun a => jointWord_value D ψ.toRingHom hψ literal hl a, ?_⟩
  rw [value_rename_joint]
  change value (evalName ψ.toRingHom ∘ publicInterpret D) W ≠ _
  rw [← value_rename_joint, hW]
  exact survives_marker ψ.toRingHom _ _ _ _ hm

end
end HaltingLCS.LiteralTests
