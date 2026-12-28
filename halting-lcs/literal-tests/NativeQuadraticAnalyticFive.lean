import FiveFamilies
import BinaryCanonicalLaw
import BinaryFiniteSupport

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! The five literal families for an arbitrary finite alphabet, with
genuine degree-two/full degree-four coefficient spaces. The marked
system is supplied by its degree-two relator subspace, not by old tiles. -/
namespace HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.DetectingSupport HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable
open HaltingGroupWitness
open scoped BigOperators

noncomputable section
structure QuarterSampler (V : Type) [AddCommGroup V] [Module (ZMod 2) V] where
  Seed : Type
  finiteSeeds : Fintype Seed
  nonemptySeeds : Nonempty Seed
  run : Seed → V
  detects : @Detecting Seed V finiteSeeds _ _ (1/4) run

instance {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (D : QuarterSampler V) :
    Fintype D.Seed := D.finiteSeeds

instance {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (D : QuarterSampler V) :
    Nonempty D.Seed := D.nonemptySeeds

def fromBasis {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V) : QuarterSampler V := by
  cases d with
  | zero => exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, zeroSample_detecting b _⟩
  | succ d =>
    exact ⟨CanonicalField (d+1) × CanonicalField (d+1), inferInstance, inferInstance,
      basisSample b, basisSample_detecting (Nat.zero_lt_succ d) b⟩

variable (A : Type)
abbrev V1 := coefficients A 2
abbrev V2 := coefficients A 4
abbrev Rel := Submodule (ZMod 2) (V1 A)

structure Bases (R : Rel A) where
  firstDim : ℕ
  relDim : ℕ
  secondDim : ℕ
  first : Module.Basis (Fin firstDim) (ZMod 2) (V1 A)
  rel : Module.Basis (Fin relDim) (ZMod 2) R
  second : Module.Basis (Fin secondDim) (ZMod 2) (V2 A)

def canonicalBases [Finite A] (R : Rel A) : Bases A R := by
  letI : Module.Free (ZMod 2) R := Module.Free.of_divisionRing (ZMod 2) R
  exact ⟨_,_,_,Module.finBasis (ZMod 2) (V1 A),
    Module.finBasis (ZMod 2) R, Module.finBasis (ZMod 2) (V2 A)⟩

variable {A} {R : Rel A} (b : Bases A R)
def law₁ : QuarterSampler (V1 A) := fromBasis b.first
def lawR : QuarterSampler R := fromBasis b.rel
abbrev Seeds₁ := (law₁ b).Seed
abbrev SeedsR := (lawR b).Seed
abbrev Seeds₂ := Seeds₁ b × Seeds₁ b
def coeff₁ (z : Seeds₁ b) : BinaryAlgebra A := ((law₁ b).run z).val
def coeffR (z : SeedsR b) : BinaryAlgebra A := ((lawR b).run z).val.val
def secondRun (z : Seeds₂ b) : V2 A :=
  coefficientProduct 2 2 ((law₁ b).run z.1) ((law₁ b).run z.2)
def coeff₂ (z : Seeds₂ b) : BinaryAlgebra A := (secondRun b z).val

theorem coeff₂_detects : Detecting (1/16) (secondRun b) := by
  change Detecting (1/16) (fun z : Seeds₂ b => coefficientProduct 2 2 ((law₁ b).run z.1) ((law₁ b).run z.2))
  convert product_detecting (coefficientProduct 2 2) (functional_sees_product 2 2)
    (law₁ b).run (law₁ b).run (1/4) (1/4) (law₁ b).detects (law₁ b).detects
    (by norm_num) using 1
  norm_num

variable (r : ℕ) (hr : 4 < r)
abbrev RawName := HaltingLCSRootWords.Name r hr (BinaryAlgebra A)
abbrev Trial := Σ f : Family, Seeds r hr (SeedsR b) (Seeds₁ b) (Seeds₂ b) f
def word (s : Trial b r hr) : Word (RawName (A := A) r hr) :=
  test r hr _ _ _ (coeffR b) (coeff₁ b) (coeff₂ b) s.1 s.2
def weight (s : Trial b r hr) : ℚ := seedWeight r hr _ _ _ s
theorem weight_pos (s : Trial b r hr) : 0 < weight b r hr s := seedWeight_pos r hr _ _ _ s
theorem weight_sum : ∑ s, weight b r hr s = 1 := seedWeight_normalized r hr _ _ _
def relationSet : Set (BinaryAlgebra A) := Set.range (fun a : R => a.val.val)
theorem word_tested (s : Trial b r hr) : Tested (relationSet (R := R)) (word b r hr s) :=
  tested r hr _ _ _ (P := relationSet (R := R)) (coeffR b) (coeff₁ b) (coeff₂ b)
    (fun z => ⟨(lawR b).run z, rfl⟩) s.1 s.2
theorem word_length (s : Trial b r hr) : (word b r hr s).length ≤ 5 := tested_length (word_tested b r hr s)
def ValidName : RawName (A := A) r hr → Prop
  | .root _ _ _ a => a ∈ V2 A
  | .binary _ => True

theorem one_mem_V2 : (1 : BinaryAlgebra A) ∈ V2 A := by
  change wordElement ([] : List A) ∈ V2 A
  exact word_mem_coefficients [] (by simp)

theorem letter_valid (s : Trial b r hr) (l : RawName (A := A) r hr × Bool)
    (hl : l ∈ word b r hr s) : ValidName (A := A) r hr l.1 := by
  have h1 (z : Seeds₁ b) : coeff₁ b z ∈ V2 A :=
    coefficients_mono (by decide : 2 ≤ 4) ((law₁ b).run z).property
  have hR (z : SeedsR b) : coeffR b z ∈ V2 A :=
    coefficients_mono (by decide : 2 ≤ 4) ((lawR b).run z).val.property
  have h2 (z : Seeds₂ b) : coeff₂ b z ∈ V2 A :=
    (coefficientProduct 2 2 ((law₁ b).run z.1) ((law₁ b).run z.2)).property
  have hprod (a c : Seeds₁ b) : coeff₁ b a * coeff₁ b c ∈ V2 A := h2 (a,c)
  rcases s with ⟨f,z⟩
  cases f with
  | rel =>
    simp [word, test, relWord, letter] at hl
    rw [hl]
    exact hR z
  | table =>
    rcases z with ⟨g,h⟩ | p
    · simp [word, test, tableWord] at hl
      rcases hl with (rfl | rfl | rfl) <;> trivial
    · simp [word, test, idWord] at hl
      rcases hl with (rfl | rfl)
      · trivial
      · exact one_mem_V2
  | comm =>
    rcases z with ⟨p,a,c⟩
    simp [word, test, compatibleWord, MatrixGroupWords.wordComm, relWord, letter, wordInverse] at hl
    rcases hl with (rfl | rfl | rfl | rfl)
    all_goals exact h2 _
  | mul =>
    rcases z with ⟨p,a,c⟩
    simp [word, test, chainWord, MatrixGroupWords.wordComm, relWord, letter, wordInverse] at hl
    rcases hl with (rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact h1 _ | exact hprod _ _
  | perm =>
    rcases z with ⟨⟨σ,p⟩,a⟩
    simp [word, test, relabelWord] at hl
    rcases hl with (rfl | rfl | rfl | rfl)
    all_goals first | exact h1 _ | trivial


/-- The same five-family law has a finite witness separating the actual
marker, whenever the supplied finite algebra kills the relator space. -/
theorem five_family_positive {Q : Type} [Ring Q] [Algebra (ZMod 2) Q] [Finite Q]
    (φ : BinaryAlgebra A →+* Q) (hR : ∀ a : R, φ a.val.val = 0)
    (q : Root r hr) (mark : V1 A) (hm : φ mark.val ≠ 0) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : RawName (A := A) r hr → G),
      (∀ s : Trial b r hr, value f (word b r hr s) = 1) ∧
      value f (relWord q.val.1 q.val.2 q.property mark.val) ≠ 1 := by
  have h : ∀ a ∈ relationSet (R := R), φ a = 0 := by
    rintro a ⟨v,rfl⟩
    exact hR v
  obtain ⟨G,hG,hF,f,hf,hmf⟩ := finite_root_model φ (relationSet (R := R)) h
    q.val.1 q.val.2 q.property mark.val hm
  exact ⟨G,hG,hF,f,fun s => hf _ (word_tested b r hr s),hmf⟩
end
end HaltingLCS.NativeQuadraticAnalytic
#print axioms HaltingLCS.NativeQuadraticAnalytic.coeff₂_detects
#print axioms HaltingLCS.NativeQuadraticAnalytic.word_length

#print axioms HaltingLCS.NativeQuadraticAnalytic.five_family_positive
