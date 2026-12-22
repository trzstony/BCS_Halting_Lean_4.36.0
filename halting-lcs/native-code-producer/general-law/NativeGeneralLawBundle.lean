import MachineFive
import NativeStableRootCode
import NativeBasisParametricFive
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodePresentation
import JoinedLaw
import RationalSupport
import NativeLiteralFiveFidelity
import NativeRootMassWeights
import NativeRegistryNormalization
import NativeLiteralFiveOccurrenceLaw
import NativeBasisParametricAnalytic
import JointDefect
import NativeLiteralSampleOccurrences
import ActualReplacement
import NativeBasisParametricTransfer
import NativeUniformSeparationCore
import UniformSeparation
import FinNonhaltingSequence
import HaltingLCSLocalSoundness
import SerializerValue
import Papers.LowTotalDegree.BCSHalting.LiveVerifierQuestionValue
import Papers.LowTotalDegree.BCSHalting.OutcomeLegalize
import NativeCodeWeightedJoin
import LiteralRowCopy
import SerializerPositive
import NativeLiteralFiveTemplates
import ActualRoundedPeriodic
import GadgetCompactFidelity
import GadgetCompactNames

set_option linter.unusedSectionVars false

section -- NativeBasisParametricJoint

set_option autoImplicit false
open scoped BigOperators

/-! Basis-parametric joint support: both the sampled literal bases
and the additive code coordinate equivalence are supplied explicitly.
 Literal root and binary table letters share the public alphabet with
the designated symbols of the exact Section 3 tests. Proof-only letters
remain tagged by their root pair, even when they evaluate identically. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Turing Matrix
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NormalizedTiling HaltingLCS.DetectingSupport
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable
open HaltingLCSFiniteMatrixRoots HaltingGroupWitness
open CVYBase (Binary)
open HaltingLCSCodeNamedPresentation (generatorLabel)

open HaltingLCS.LiteralTests HaltingLCS.NativeBasisParametricFive

noncomputable section

structure PairRegistry (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) where
  codeDim : ℕ
  coords : V2 T ≃ₗ[ZMod 2] Binary codeDim
  width : Root r hr → ℕ
  label : (q : Root r hr) → Fin (width q) ↪ V2 T
  law : (q : Root r hr) → PMF (Fin (width q))
  presentation : (q : Root r hr) →
      HaltingLCS.NativeStableRootCode.Model (fun i => coords (label q i)) (law q) :=
    fun q => HaltingLCS.NativeStableRootCode.standard (fun i => coords (label q i)) (law q)

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} (D : PairRegistry T r hr)

local instance finiteTileGenerator : Finite (TilingGenerator T.length) :=
  Finite.of_injective (FourRelatorCompiler.index T) (FourRelatorCompiler.index_injective T)

abbrev Coeff := BinaryAlgebra (TilingGenerator T.length)
def codeVector (q : Root r hr) (i : Fin (D.width q)) : Binary D.codeDim :=
  D.coords (D.label q i)

theorem codeVector_injective (q : Root r hr) : Function.Injective (codeVector D q) :=
  (D.coords).injective.comp (D.label q).injective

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

def publicInterpret : PublicName D → Names T r hr
  | .inl g => .binary g
  | .inr ⟨q, j⟩ => .root q.val.1 q.val.2 q.property (D.label q j).val

def auxiliaryInterpret (q : Root r hr) (s : CodeGen D q) : Names T r hr :=
  .root q.val.1 q.val.2 q.property ((D.coords).symm
    ((D.presentation q).label s)).val

def jointInterpret : JointName D → Names T r hr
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
def pairHom (φ : Coeff (T := T) →+* B) (q : Root r hr) :
    Multiplicative (Binary D.codeDim) →* (Matrix (Index r) (Index r) B)ˣ where
  toFun a := coeffRoot φ q.val.1 q.val.2 q.property.1
    ((D.coords).symm a.toAdd).val
  map_one' := by
    change coeffRoot φ q.val.1 q.val.2 q.property.1
      ((D.coords).symm 0).val = _
    rw [map_zero]
    exact coeffRoot_relator φ q.property.1 0 (map_zero φ)
  map_mul' x y := by
    change coeffRoot φ q.val.1 q.val.2 q.property.1
      ((D.coords).symm (x.toAdd + y.toAdd)).val = _
    rw [map_add]
    exact coeffRoot_add φ q.property.1 _ _

def jointAssignment (φ : Coeff (T := T) →+* B) : JointName D → (Matrix (Index r) (Index r) B)ˣ :=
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

theorem codeWord_value (φ : Coeff (T := T) →+* B) (q : Root r hr) (w : CodeWord D q) :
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

variable (S : Bases T)

abbrev JointTicket := Trial S r hr ⊕ (Σ q : Root r hr, CodeWord D q)

instance jointTicketFintype : Fintype (JointTicket D S) := inferInstance

def jointWord (literal : Trial S r hr → Word (PublicName D)) :
    JointTicket D S → Word (JointName D)
  | .inl a => rename Sum.inl (literal a)
  | .inr ⟨q, w⟩ => codeWord D q w

theorem jointWord_length (literal : Trial S r hr → Word (PublicName D))
    (hl : ∀ a, rename (publicInterpret D) (literal a) = word S r hr a)
    (a : JointTicket D S) : (jointWord D S literal a).length ≤ 5 := by
  rcases a with a | ⟨q,w⟩
  · have h := congrArg List.length (hl a)
    simp only [rename, List.length_map] at h
    have hlen := word_length S r hr a
    simpa only [jointWord, rename, List.length_map, h] using hlen
  · exact (codeWord_length D q w).trans (by decide)

theorem jointWord_value (φ : Coeff (T := T) →+* B)
    (hφ : ∀ a ∈ relationSet T, φ a = 0)
    (literal : Trial S r hr → Word (PublicName D))
    (hl : ∀ a, rename (publicInterpret D) (literal a) = word S r hr a)
    (a : JointTicket D S) : value (jointAssignment D φ) (jointWord D S literal a) = 1 := by
  rcases a with a | ⟨q,w⟩
  · change value (jointAssignment D φ) (rename Sum.inl (literal a)) = _
    rw [value_rename_joint]
    change value (evalName φ ∘ publicInterpret D) (literal a) = _
    rw [← value_rename_joint, hl a]
    exact tested_value φ hφ (word_tested S r hr a)
  · exact codeWord_value D φ q w

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.codeWord_value
#print axioms HaltingLCS.NativeBasisParametricJoint.jointWord_length
#print axioms HaltingLCS.NativeBasisParametricJoint.jointWord_value
end

section -- NativeBasisParametricJointLaw

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 3200
open scoped BigOperators

/-! The exact semantic joint weighting accepts the same arbitrary bases
as the native five-family law, plus an explicitly chosen additive code
coordinate system. No assertion identifies this with the default law. -/

namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness CVY.Weighted
open HaltingLCS.LiteralTests (Root V2 joinedWeight joinedWeight_pos joinedWeight_normalized
  massRat massRat_pos massRat_support_total supportedWeight supportedWeight_pos supportedWeight_sum)
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.NativeRootMassArithmetic (LabelRecord value)
open HaltingLCS.NativeCoefficientProduct (interpret)
open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis
open HaltingLCS.NativeLiteralFiveEmission (coeffWire_interpret)
open CVYBase (Binary)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}

structure RowRegistry (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) where
  rows : Root r hr → List LabelRecord
  widthExact : ∀ q a, a ∈ rows q → a.1.length = (words 16 (10+2*T.length)).length
  unique : ∀ q, ((rows q).map Prod.fst).Nodup
  positive : ∀ q a, a ∈ rows q → 0 < value a.2
  normalized : ∀ q, ((rows q).map (value ∘ Prod.snd)).sum = 1

variable (R : RowRegistry T r hr)

def rowLabel (q : Root r hr) (i : Fin (R.rows q).length) : V2 T :=
  interpret (generatorEquiv T.length) 16 ((R.rows q).get i).1

theorem rowLabel_injective (q : Root r hr) : Function.Injective (rowLabel R q) := by
  intro i j h
  have hi := R.widthExact q _ (List.get_mem _ i)
  have hj := R.widthExact q _ (List.get_mem _ j)
  have he := congrArg (coeffWire (T := T)) h
  simp only [rowLabel, coeffWire_interpret T _ hi, coeffWire_interpret T _ hj] at he
  let ei : Fin ((R.rows q).map Prod.fst).length := i.cast (List.length_map ..).symm
  let ej : Fin ((R.rows q).map Prod.fst).length := j.cast (List.length_map ..).symm
  have hh : ((R.rows q).map Prod.fst).get ei = ((R.rows q).map Prod.fst).get ej := by
    change ((R.rows q).map Prod.fst)[ei.val] = ((R.rows q).map Prod.fst)[ej.val]
    rw [List.getElem_map, List.getElem_map]
    exact he
  have heij : ei = ej := (List.Nodup.get_inj_iff (R.unique q)).mp hh
  exact Fin.ext (congrArg (fun k : Fin ((R.rows q).map Prod.fst).length => k.val) heij)

def rowWeight (q : Root r hr) (i : Fin (R.rows q).length) : ℚ≥0 :=
  ⟨value ((R.rows q).get i).2, (R.positive q _ (List.get_mem _ _)).le⟩

theorem rowWeight_total (q : Root r hr) : ∑ i, rowWeight R q i = 1 := by
  apply NNRat.coe_injective
  rw [NNRat.cast_sum, NNRat.cast_one]
  change (∑ i : Fin (R.rows q).length, (value ∘ Prod.snd) ((R.rows q).get i)) = 1
  rw [← List.sum_ofFn]
  rw [show (List.ofFn fun i => (value ∘ Prod.snd) ((R.rows q).get i)) = _ from
    List.ofFn_getElem_eq_map (R.rows q) (value ∘ Prod.snd)]
  exact R.normalized q

def rowPairRegistry : PairRegistry T r hr where
  codeDim := (words 16 (10+2*T.length)).length
  coords := (basis (generatorEquiv T.length) 16).equivFun
  width q := (R.rows q).length
  label q := ⟨rowLabel R q, rowLabel_injective R q⟩
  law q := rationalLaw (rowWeight R q) (rowWeight_total R q)

theorem rowPairRegistry_rational (q : Root r hr) :
    HasRationalMass ((rowPairRegistry R).law q) :=
  hasRationalMass_rationalLaw (rowWeight R q) (rowWeight_total R q)

theorem rowPairRegistry_coordinates (q : Root r hr) (i : Fin (R.rows q).length) :
    codeVector (rowPairRegistry R) q i =
      HaltingLCS.NativeBinarySelection.rowVec (rowPairRegistry R).codeDim ((R.rows q).get i).1 := by
  unfold codeVector rowPairRegistry rowLabel interpret
  exact LinearEquiv.apply_symm_apply _ _

variable (D : PairRegistry T r hr) (S : Bases T)
variable (hD : ∀ q, HasRationalMass (D.law q))

def additiveLaw (q : Root r hr) :=
  (D.presentation q).relatorLaw

include hD in
theorem additiveLaw_rational (q : Root r hr) : HasRationalMass (additiveLaw D q) :=
  (D.presentation q).rationalLaw (hD q)

def additiveWeight (q : Root r hr) (w : CodeWord D q) : ℚ :=
  massRat (additiveLaw D q) (additiveLaw_rational D hD q) w.val

theorem additiveWeight_pos (q : Root r hr) (w : CodeWord D q) :
    0 < additiveWeight D hD q w :=
  massRat_pos (additiveLaw D q) (additiveLaw_rational D hD q) w

theorem additiveWeight_total (q : Root r hr) : ∑ w, additiveWeight D hD q w = 1 := by
  let : Fintype (additiveLaw D q).support :=
    (D.presentation q).finiteLaw.fintype
  exact massRat_support_total (additiveLaw D q) (additiveLaw_rational D hD q)

def jointWeight : JointTicket D S → ℚ :=
  joinedWeight (weight S r hr) (additiveWeight D hD)

theorem jointWeight_pos (a : JointTicket D S) : 0 < jointWeight D S hD a :=
  joinedWeight_pos _ _ (weight_pos S r hr) (additiveWeight_pos D hD) a

theorem jointWeight_total : ∑ a, jointWeight D S hD a = 1 :=
  joinedWeight_normalized _ _ (weight_sum S r hr) (additiveWeight_total D hD)

variable (literal : Trial S r hr → Word (PublicName D))

def supportMass (a : Set.range (jointWord D S literal)) : ℚ :=
  supportedWeight (jointWord D S literal) (jointWeight D S hD) a

theorem supportMass_pos (a : Set.range (jointWord D S literal)) :
    0 < supportMass D S hD literal a :=
  supportedWeight_pos _ _ (jointWeight_pos D S hD) a

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.rowLabel_injective
#print axioms HaltingLCS.NativeBasisParametricJoint.rowPairRegistry_coordinates
#print axioms HaltingLCS.NativeBasisParametricJoint.jointWeight_total
#print axioms HaltingLCS.NativeBasisParametricJoint.supportMass_pos
end

section -- NativeActualRowRegistry

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
open scoped BigOperators

/-! The checked compiled list of per-root rational laws supplies the
semantic row registry with the same exact sixteen-word coordinates. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests (Root V2)
open HaltingLCS.NativeLiteralFiveEmission
open HaltingLCS.NativeLiteralBasisBridge
open HaltingLCS.NativeLiteralFiveOccurrenceLaw
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.NativeWordArrays
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootRegistry
open HaltingLCS.NativeRootMassArithmetic

noncomputable section

variable (T : Wang.TileSet) (rs : List Row)
variable (hw : ∀ x ∈ rs, x.length = firstWidth T) (he : CorrectRows T rs)

local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "BB" => nativeBases T rs hw he
local notation "Q₀" => (count T,rs)

attribute [local irreducible] manuscriptRank words

private theorem wireWord_root_width (s : Trial BB rr hh) (q : Pair) (a : Row) (b : Bool)
    (hm : root q a b ∈ wireWord BB rr hh s) : a.length = (words 16 (count T)).length := by
  unfold wireWord at hm
  obtain ⟨⟨⟨name,hname⟩,sgn⟩,_,hn⟩ := List.mem_map.mp hm
  have hn' := congrArg Prod.fst hn
  cases name with
  | binary g =>
    change Sum.inr (tableWire rr g) = (Sum.inl (q.1,q.2,a) : WireName) at hn'
    cases hn'
  | root i j h x =>
    change Sum.inl (indexWire rr i,indexWire rr j,coeffWire ⟨x,hname⟩) =
      Sum.inl (q.1,q.2,a) at hn'
    have ha := congrArg (fun p : ℕ × ℕ × Row => p.2.2) (Sum.inl.inj hn')
    change coeffWire ⟨x,hname⟩ = a at ha
    rw [← ha, coeffWire, List.length_ofFn]

private theorem member_branch_word (f : HaltingLCS.LiteralTests.Family) (t : WeightedWord)
    (ht : t ∈ weighted (canonicalBranch T rr hh BB f)) :
    ∃ s : Trial BB rr hh, t.1 = wireWord BB rr hh s := by
  obtain ⟨w,hw',rfl⟩ := (weighted_support _ _).mp ht
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw'
  exact ⟨⟨f,z⟩,rfl⟩

private theorem member_native_word (t : WeightedWord) (ht : t ∈ fromDense Q₀) :
    ∃ s : Trial BB rr hh, t.1 = wireWord BB rr hh s := by
  have hperm := nativeWeighted_perm T rs hw he rr hh
  have hm : t ∈ canonicalWeighted T rr hh BB := hperm.mem_iff.mp ht
  simp only [canonicalWeighted, List.mem_append] at hm
  rcases hm with (((h | h) | h) | h) | h
  · exact member_branch_word T rs hw he .rel t h
  · exact member_branch_word T rs hw he .table t h
  · exact member_branch_word T rs hw he .comm t h
  · exact member_branch_word T rs hw he .mul t h
  · exact member_branch_word T rs hw he .perm t h

variable (mark : Row)
local notation "regInput" => (count T,mark,fromDense Q₀)
local notation "lab" => (fun q => labels (pairCode q) markerPair regInput)

def actualRegistryRows (q : Root rr hh) : List LabelRecord :=
  labelWeights (literalBranches Q₀,pairCode q,lab q)

theorem actualRegistryRows_mem (q : Root rr hh) :
    (pairCode q, actualRegistryRows T rs mark q) ∈ literalRootLaws (Q₀,mark) := by
  unfold actualRegistryRows literalRootLaws
  refine List.mem_map.mpr ⟨(pairCode q,lab q), ?_, rfl⟩
  apply mem_registryFor.mpr
  exact ⟨mem_allPairs.mpr ⟨q,rfl⟩,rfl⟩

theorem actualRegistryRows_names (q : Root rr hh) :
    (actualRegistryRows T rs mark q).map Prod.fst = (lab q).map Prod.fst := by
  simp only [actualRegistryRows, labelWeights, NativeRootMassArithmetic.normalize, integerLabels, List.map_map,
    Function.comp_def]

include hw he in
theorem actualRegistryRows_width (hm : mark.length = (words 16 (count T)).length)
    (q : Root rr hh) (x : LabelRecord) (hx : x ∈ actualRegistryRows T rs mark q) :
    x.1.length = (words 16 (count T)).length := by
  have h : x.1 ∈ ((lab q).map Prod.fst) := by
    rw [← actualRegistryRows_names T rs mark q]
    exact List.mem_map_of_mem hx
  have hl : x.1 ∈ labelRows (pairCode q) markerPair regInput := by
    simpa only [labels_rows] using h
  rcases mem_labelRows.mp hl with ⟨t,ht,hu⟩ | h₁ | ⟨_,h₂⟩
  · obtain ⟨s, hs⟩ := member_native_word T rs hw he t ht
    rw [countAt_eq_signed, occurrencesOf_exact] at hu
    by_cases h : 0 < t.1.count (root (pairCode q) x.1 false)
    · have h' := List.count_pos_iff.mp h
      rw [hs] at h'
      exact wireWord_root_width T rs hw he s _ _ _ h'
    · have h' : 0 < t.1.count (root (pairCode q) x.1 true) := by omega
      have h'' := List.count_pos_iff.mp h'
      rw [hs] at h''
      exact wireWord_root_width T rs hw he s _ _ _ h''
  · rw [h₁]
    exact one16_width _
  · rwa [h₂]

attribute [local irreducible] actualRegistryRows literalRootLaws

theorem actualRegistryRows_positive (q : Root rr hh) (a : LabelRecord)
    (ha : a ∈ actualRegistryRows T rs mark q) : 0 < NativeRootMassArithmetic.value a.2 := by
  have h := actualRegistryRows_mem T rs mark q
  exact literalRootLaws_positive (Q₀,mark) (pairCode q, actualRegistryRows T rs mark q) h a ha

theorem actualRegistryRows_normalized (q : Root rr hh) :
    ((actualRegistryRows T rs mark q).map (NativeRootMassArithmetic.value ∘ Prod.snd)).sum = 1 := by
  have h := actualRegistryRows_mem T rs mark q
  exact literalRootLaws_normalized (Q₀,mark) (pairCode q, actualRegistryRows T rs mark q) h

def actualRowRegistry (hm : mark.length = (words 16 (count T)).length) : RowRegistry T rr hh where
  rows := actualRegistryRows T rs mark
  widthExact := actualRegistryRows_width T rs hw he mark hm
  unique q := by rw [actualRegistryRows_names]; exact labels_nodup _ _ _
  positive := actualRegistryRows_positive T rs mark
  normalized := actualRegistryRows_normalized T rs mark

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.actualRegistryRows_width
#print axioms HaltingLCS.NativeBasisParametricJoint.actualRowRegistry
end

section -- NativeBasisParametricCodeStability

set_option autoImplicit false
set_option maxHeartbeats 760000
open scoped BigOperators Matrix.Norms.Frobenius

/-! Per-root additive-code stability and the exact change of additive
coordinate system into the basis-parametric analytic root layer. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY
open HaltingLCSCodeNamedPresentation (realExpect)
open CVYBase (Binary hsSq hsSq_nonneg)
open CVY.Weighted
open HaltingLCS.LiteralTests (Root massRat_toReal supportedWeight_real_transport
  additive_pair_le_joined joined_mean_eq seedWeight)
open HaltingLCS.NativeBasisParametricFive

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : PairRegistry T r hr) (B : Bases T)
variable (hR : ∀ q, HasRationalMass (R.law q))
variable (literal : Trial B r hr → Word (PublicName R))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

def wordDefect (U : JointName R → unitary (Matrix D D ℂ)) (w : Word (JointName R)) : ℝ :=
  hsSq ((value U w).val - 1)

local instance : Fintype (Set.range (jointWord R B literal)) := Fintype.ofFinite _

def jointMean (U : JointName R → unitary (Matrix D D ℂ)) : ℝ :=
  ∑ x : Set.range (jointWord R B literal),
    (supportMass R B hR literal x : ℝ) * wordDefect R U x.val

omit [Nonempty D] in
theorem jointMean_eq (U : JointName R → unitary (Matrix D D ℂ)) :
    jointMean R B hR literal U =
      ∑ a : JointTicket R B, (jointWeight R B hR a : ℝ) * wordDefect R U (jointWord R B literal a) :=
  supportedWeight_real_transport _ _ _

theorem per_pair_code_defect_le (c : Word (JointName R) → ℝ) (hc : ∀ w, 0 ≤ c w) (q : Root r hr) :
    (∑ a : CodeWord R q, (additiveWeight R hR q a : ℝ) * c (jointWord R B literal (.inr ⟨q,a⟩))) ≤
      (2 * Fintype.card (Root r hr) : ℝ) *
        ∑ x : Set.range (jointWord R B literal), (supportMass R B hR literal x : ℝ) * c x.val := by
  unfold supportMass
  rw [show _ = ∑ a : JointTicket R B, (jointWeight R B hR a : ℝ) * c (jointWord R B literal a)
    from supportedWeight_real_transport _ _ _]
  exact additive_pair_le_joined
    (L := Trial B r hr) (P := Root r hr) (C := fun p => ↥(CodeWord R p))
    (weight B r hr) (additiveWeight R hR)
    (fun a => (weight_pos B r hr a).le) (fun p w => (additiveWeight_pos R hR p w).le)
    (fun a => c (jointWord R B literal a)) (fun _ => hc _) q

omit [Nonempty D] in
theorem actual_code_mean_eq (U : JointName R → unitary (Matrix D D ℂ)) (q : Root r hr) :
    realExpect (additiveLaw R q)
      (fun w => hsSq ((CVYFullWordWalk.eval (U ∘ codeName R q) w).val - 1)) =
    ∑ a : CodeWord R q,
      (additiveWeight R hR q a : ℝ) *
        wordDefect R U (jointWord R B literal (.inr ⟨q,a⟩)) := by
  classical
  let P := additiveLaw R q
  let C := CodeGen R q
  let c : CVYFullWordWalk.Word C → ℝ :=
    fun w => hsSq ((CVYFullWordWalk.eval (U ∘ codeName R q) w).val - 1)
  let f := fun w => (P w).toReal * c w
  have hf : Function.support f ⊆ P.support := by
    intro w h
    by_contra hn
    have hz : P w = 0 := by simpa [PMF.mem_support_iff] using hn
    apply h
    simp [f, hz]
  change ∑' w, f w = _
  rw [← tsum_subtype_eq_of_support_subset hf]
  let : Fintype P.support := (R.presentation q).finiteLaw.fintype
  rw [tsum_fintype (L := SummationFilter.unconditional _) (fun w : P.support => f w.val)]
  apply Finset.sum_congr rfl
  intro a _
  have hm : (P a.val).toReal = (additiveWeight R hR q a : ℝ) :=
    massRat_toReal _ _ _
  dsimp only [f]
  rw [hm]
  congr 1
  change c a.val = hsSq ((value U (rename (codeName R q) a.val)).val - 1)
  rw [value_rename_joint, value_eq_cvy_eval]

theorem actual_pair_stability (U : JointName R → unitary (Matrix D D ℂ)) (q : Root r hr) :
    ∃ π : Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ),
      bitRealExpect (R.law q)
        (fun j => hsSq ((U (.inl (.inr ⟨q,j⟩))).val -
          (π (Multiplicative.ofAdd (codeVector R q j))).val)) ≤
        (HaltingLCSCodePresentation.absoluteConstant * (2 * Fintype.card (Root r hr))) *
          jointMean R B hR literal U := by
  let S := R
  obtain ⟨π, hπ⟩ := (S.presentation q).stable
    (U ∘ codeName S q)
  refine ⟨π, ?_⟩
  have hb := per_pair_code_defect_le R B hR literal (wordDefect R U)
    (fun _ => hsSq_nonneg _) q
  rw [← actual_code_mean_eq R B hR literal U q] at hb
  have hc := mul_le_mul_of_nonneg_left hb HaltingLCSCodePresentation.absoluteConstant_nonneg
  rw [← mul_assoc] at hc
  have hcd (j : Fin (S.width q)) :
      codeName S q ((S.presentation q).designated j) =
        .inl (.inr ⟨q,j⟩) := codeName_designated S q j
  simp only [Function.comp_apply, hcd] at hπ
  exact hπ.trans hc


/-- Exact reparameterization of the rounded representation only. It does
not compare, replace or identify either detector's sample law. -/
def analysisRepr
    (ρ : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ)) :
    HaltingLCS.LiteralTests.PairRepr (D := D) T r hr :=
  fun q => (ρ q).comp
    (((HaltingLCS.LiteralTests.coefficientCoordinates T).symm.trans R.coords).toAddEquiv.toMultiplicative).toMonoidHom

omit [Nonempty D] in
theorem analysisRepr_value
    (ρ : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (q : Root r hr) (x : HaltingLCS.LiteralTests.V2 T) :
    HaltingLCS.LiteralTests.rootValue T r hr (analysisRepr R ρ) q x =
      ρ q (Multiplicative.ofAdd (R.coords x)) := by
  change ρ q (Multiplicative.ofAdd (R.coords ((HaltingLCS.LiteralTests.coefficientCoordinates T).symm
    (HaltingLCS.LiteralTests.coefficientCoordinates T x)))) = _
  rw [LinearEquiv.symm_apply_apply]

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.actual_pair_stability
#print axioms HaltingLCS.NativeBasisParametricJoint.analysisRepr_value
end

section -- NativeParametricReindex

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2400

/-! Canonical semantic reindexing into a supplied pair registry. This
separates coverage of the native coefficient rows from choices of
literal-sampler basis and code coordinate equivalence. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.DetectingSupport
open HaltingLCSRootWords

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : PairRegistry T r hr) (B : Bases T)

def Covers (w : Word (RawName (T := T) r hr)) : Prop :=
  ∀ x ∈ w, ∃ y : PublicName R, publicInterpret R y = x.1

theorem cover_from_roots (w : Word (RawName (T := T) r hr))
    (h : ∀ (q : Root r hr) (a : BinaryAlgebra (TilingGenerator T.length)) (s : Bool),
      (.root q.val.1 q.val.2 q.property a,s) ∈ w →
        ∃ j : Fin (R.width q), (R.label q j).val = a) : Covers R w := by
  rintro ⟨x,b⟩ hx
  cases x with
  | binary g => exact ⟨.inl g,rfl⟩
  | root i j hq a =>
    let q : Root r hr := ⟨(i,j),hq⟩
    obtain ⟨k,hk⟩ := h q a b hx
    exact ⟨.inr ⟨q,k⟩, congrArg (Name.root i j hq) hk⟩

def reindex (w : Word (RawName (T := T) r hr)) (h : Covers R w) : Word (PublicName R) :=
  w.attach.map (fun x => ((h x.val x.property).choose,x.val.2))

theorem reindex_exact (w : Word (RawName (T := T) r hr)) (h : Covers R w) :
    rename (publicInterpret R) (reindex R w h) = w := by
  simp only [rename, reindex, List.map_map, Function.comp_def]
  have hh : (fun l : {x // x ∈ w} =>
      (publicInterpret R (h l.val l.property).choose,l.val.2)) = Subtype.val := by
    funext l
    exact Prod.ext (h l.val l.property).choose_spec rfl
  rw [hh]
  exact List.attach_map_subtype_val _

def reindexedLaw (h : ∀ s : Trial B r hr, Covers R (word B r hr s)) :
    Trial B r hr → Word (PublicName R) :=
  fun s => reindex R (word B r hr s) (h s)

theorem reindexedLaw_exact (h : ∀ s : Trial B r hr, Covers R (word B r hr s))
    (s : Trial B r hr) :
    rename (publicInterpret R) (reindexedLaw R B h s) = word B r hr s :=
  reindex_exact _ _ _

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.reindexedLaw_exact
end

section -- NativeActualLiteralReindex

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3150

/-! Native catalogue coverage gives an exact reindexing of every literal
seed into the parametric joint presentation's supplied registry. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendTable HaltingLCSRootWords
open HaltingLCS.DetectingSupport
open HaltingLCS.LiteralTests (Root V2)
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.NativeLiteralFiveEmission
open HaltingLCS.NativeLiteralBasisBridge
open HaltingLCS.NativeLiteralFiveOccurrenceLaw
open HaltingLCS.NativeLiteralSampleOccurrences (allSeeds mem_allSeeds)
open HaltingLCS.NativeRootRegistry
open HaltingLCS.NativeRootMassArithmetic (LabelRecord)
open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows

noncomputable section
variable (T : Wang.TileSet) (rs : List Row)
variable (hw : ∀ a ∈ rs, a.length = firstWidth T) (he : CorrectRows T rs)
variable (mark : Row) (hm : mark.length = (words 16 (count T)).length)
local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "BB" => nativeBases T rs hw he
local notation "Q₀" => (count T,rs)
local notation "RR" => actualRowRegistry T rs hw he mark hm
local notation "DD" => rowPairRegistry RR
attribute [local irreducible] manuscriptRank words NativeStableRootCode.standard

theorem every_trial_occurs (s : Trial BB rr hh) :
    ∃ t ∈ fromDense Q₀, t.1 = wireWord BB rr hh s := by
  let w := wireWord BB rr hh s
  let l := canonicalBranch T rr hh BB s.1
  have hl : w ∈ l := List.mem_map.mpr ⟨s.2, mem_allSeeds _ _,rfl⟩
  let t : WeightedWord := (w,1,5*l.length)
  have ht : t ∈ weighted l := (weighted_support l t).mpr ⟨w,hl,rfl⟩
  have hh' : t ∈ canonicalWeighted T rr hh BB := by
    simp only [canonicalWeighted, List.mem_append]
    rcases s with ⟨f,a⟩
    cases f
    · exact Or.inl (Or.inl (Or.inl (Or.inl ht)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ht)))
    · exact Or.inl (Or.inl (Or.inr ht))
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ht
  exact ⟨t,(nativeWeighted_perm T rs hw he rr hh).mem_iff.mpr hh',rfl⟩

theorem actual_trial_covered (s : Trial BB rr hh) : Covers DD (word BB rr hh s) := by
  apply cover_from_roots
  intro q a b hab
  have hv := letter_valid BB rr hh s _ hab
  change a ∈ V2 T at hv
  let A : V2 T := ⟨a,hv⟩
  let row := coeffWire A
  obtain ⟨t,ht,htEq⟩ := every_trial_occurs T rs hw he s
  have hmem : root (pairCode q) row b ∈ t.1 := by
    rw [htEq, wireWord_rawMap]
    refine List.mem_map.mpr ⟨(.root q.val.1 q.val.2 q.property a,b),hab,?_⟩
    simp [rawWire,hv,root,pairCode,row,A]
  have hseen : 0 < countAt (pairCode q) row t.1 := by
    rw [countAt_eq_signed, occurrencesOf_exact]
    have hc := List.count_pos_iff.mpr hmem
    cases b <;> simp_all
  have hrow : row ∈ (actualRegistryRows T rs mark q).map Prod.fst := by
    rw [actualRegistryRows_names, labels_rows]
    exact mem_labelRows.mpr (Or.inl ⟨t,ht,hseen⟩)
  obtain ⟨y,hy,hval⟩ := List.mem_map.mp hrow
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  let j' : Fin ((DD).width q) := j
  refine ⟨j',?_⟩
  change ((DD).label q j').val = A.val
  apply congrArg (fun x : V2 T => x.val)
  apply coeffWire_injective
  have hwidth := actualRegistryRows_width T rs hw he mark hm q _ (List.get_mem _ j)
  change coeffWire (HaltingLCS.NativeCoefficientProduct.interpret
    (NativeWordBasis.generatorEquiv T.length) 16 ((actualRegistryRows T rs mark q).get j).1) = row
  rw [coeffWire_interpret T _ hwidth, hval]

def actualReindexedLaw : Trial BB rr hh → Word (PublicName DD) :=
  reindexedLaw DD BB (actual_trial_covered T rs hw he mark hm)

theorem actualReindexedLaw_exact (s : Trial BB rr hh) :
    rename (publicInterpret DD) (actualReindexedLaw T rs hw he mark hm s) = word BB rr hh s :=
  reindexedLaw_exact DD BB (actual_trial_covered T rs hw he mark hm) s

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.actual_trial_covered
#print axioms HaltingLCS.NativeBasisParametricJoint.actualReindexedLaw_exact
end

section -- NativeBasisParametricReplacement

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
open scoped BigOperators Matrix.Norms.Frobenius

/-! Basis-compatible replacement after rounding the additive code.
The only registry-specific hypothesis is the occurrence allocation bound;
no equality with the old concrete basis-indexed sample law is used. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY
open CVYBase (Binary hsSq hsSq_nonneg)
open CVYFullRelatorAveraging (occurrences)
open SlofstraSixRows (hsDistance)
open CVY.Weighted
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.LiteralTests (Root distance_sq_eq joined_mean_eq)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : PairRegistry T r hr) (B : Bases T)
variable (hR : ∀ q, HasRationalMass (R.law q))
variable (literal : Trial B r hr → Word (PublicName R))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

local instance : DecidableEq (PublicName R) := Classical.decEq _

def tableAssignment (U : JointName R → unitary (Matrix D D ℂ)) (g : HaltingLCSExtendTable.Table r) :=
  U (.inl (.inl g))

def replacePublic (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ)) :
    PublicName R → unitary (Matrix D D ℂ)
  | .inl g => tableAssignment R U g
  | .inr ⟨q,j⟩ => π q (Multiplicative.ofAdd (codeVector R q j))

def labelCost (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (q : Root r hr) : Fin (R.width q) → ℝ :=
  fun j => hsSq ((U (.inl (.inr ⟨q,j⟩))).val -
    (π q (Multiplicative.ofAdd (codeVector R q j))).val)

def publicLoad (p : PublicName R) : ℝ :=
  ∑ s : Trial B r hr, (weight B r hr s : ℝ) * (occurrences p (literal s) : ℝ)

def allocation : PublicName R → ℝ
  | .inl g => publicLoad R B literal (.inl g) / 10
  | .inr ⟨q,j⟩ => (R.law q j).toReal

theorem public_decoded_eq (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ)) :
    HaltingLCS.NativeBasisParametricAnalytic.decodedName T r hr (tableAssignment R U)
      (analysisRepr R π) ∘ publicInterpret R = replacePublic R U π := by
  funext p
  rcases p with g | ⟨q,j⟩
  · rfl
  · change HaltingLCS.NativeBasisParametricAnalytic.decodedName T r hr (tableAssignment R U)
      (analysisRepr R π) (.root q.val.1 q.val.2 q.property (R.label q j).val) = _
    rw [HaltingLCS.NativeBasisParametricAnalytic.decodedName_root, analysisRepr_value]
    rfl

theorem parametric_rootMean_eq (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (hLit : ∀ a, rename (publicInterpret R) (literal a) = word B r hr a) :
    HaltingLCS.NativeBasisParametricAnalytic.rootMean T r hr (tableAssignment R U)
      (analysisRepr R π) B = ∑ a : Trial B r hr, (weight B r hr a : ℝ) *
         hsDistance (value (replacePublic R U π) (literal a)) 1 ^ 2 := by
  unfold HaltingLCS.NativeBasisParametricAnalytic.rootMean HaltingLCS.NativeBasisParametricAnalytic.rootDefect
  apply Finset.sum_congr rfl
  intro a _
  rw [← hLit a, value_rename_joint, public_decoded_eq]

theorem default_marker_eq (marks : Finset (Fin T.length))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (j : Fin (R.width (HaltingLCS.LiteralTests.markerPair r hr)))
    (hj : R.label (HaltingLCS.LiteralTests.markerPair r hr) j =
      HaltingLCS.LiteralTests.firstInclude T (HaltingLCS.DetectingSupport.literalMarker marks)) :
    HaltingLCS.LiteralTests.replacedMarker T r hr marks (analysisRepr R π) =
      π (HaltingLCS.LiteralTests.markerPair r hr)
        (Multiplicative.ofAdd (codeVector R (HaltingLCS.LiteralTests.markerPair r hr) j)) := by
  let q := HaltingLCS.LiteralTests.markerPair r hr
  change HaltingLCS.LiteralTests.rootValue T r hr (analysisRepr R π) q
    (HaltingLCS.LiteralTests.firstInclude T (HaltingLCS.DetectingSupport.literalMarker marks)) = _
  rw [← hj, analysisRepr_value]
  rfl

theorem literal_part_le (c : Word (JointName R) → ℝ) (hc : ∀ w, 0 ≤ c w) :
    (∑ a : Trial B r hr, (weight B r hr a : ℝ) * c (jointWord R B literal (.inl a))) ≤
      2 * ∑ a : JointTicket R B, (jointWeight R B hR a : ℝ) * c (jointWord R B literal a) := by
  change _ ≤ 2 * ∑ a, (HaltingLCS.LiteralTests.joinedWeight (weight B r hr)
    (additiveWeight R hR) a : ℝ) * c (jointWord R B literal a)
  rw [joined_mean_eq]
  have hn : 0 ≤ (∑ p : Root r hr, ∑ a,
    (additiveWeight R hR p a : ℝ) * c (jointWord R B literal (.inr ⟨p,a⟩))) /
    (2 * Fintype.card (Root r hr)) := by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (by exact_mod_cast (additiveWeight_pos R hR p a).le) (hc _)
  linarith only [hn]

theorem parametric_replacement
    (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (hLit : ∀ a, rename (publicInterpret R) (literal a) = word B r hr a)
    (hLoad : ∀ q j, publicLoad R B literal (.inr ⟨q,j⟩) ≤ 10 * (R.law q j).toReal) :
    HaltingLCS.NativeBasisParametricAnalytic.rootMean T r hr (tableAssignment R U)
      (analysisRepr R π) B ≤
      4 * jointMean R B hR literal U + 100 * ∑ q, bitRealExpect (R.law q) (labelCost R U π q) := by
  rw [parametric_rootMean_eq R B literal U π hLit]
  let u : PublicName R → unitary (Matrix D D ℂ) := U ∘ Sum.inl
  let v := replacePublic R U π
  let μ := allocation R B literal
  let ω := fun s : Trial B r hr => (weight B r hr s : ℝ)
  have hDom (p : PublicName R) :
      (∑ s, ω s * (occurrences p (literal s) : ℝ)) ≤ 2 * (5 : ℕ) * μ p := by
    rcases p with g | ⟨q,j⟩
    · change publicLoad R B literal (.inl g) ≤ 2 * (5 : ℕ) * (publicLoad R B literal (.inl g) / 10)
      norm_num
      ring_nf
      rfl
    · norm_num
      exact hLoad q j
  have hlen (s : Trial B r hr) : (literal s).length ≤ 5 := by
    have h := congrArg List.length (hLit s)
    simp only [rename, List.length_map] at h
    rw [h]
    exact word_length B r hr s
  have h := HaltingLCSOccurrenceReplacement.mean_replacement u v literal ω μ
    (fun s => Rat.cast_nonneg.mpr (weight_pos B r hr s).le) 5 hlen hDom
  have hmean : (∑ s, ω s * hsDistance (value u (literal s)) 1 ^ 2) ≤ 2 * jointMean R B hR literal U := by
    rw [jointMean_eq]
    refine (le_of_eq ?_).trans (literal_part_le R B hR literal (wordDefect R U) (fun _ => hsSq_nonneg _))
    apply Finset.sum_congr rfl
    intro s _
    rw [distance_sq_eq]
    unfold wordDefect
    change ω s * hsSq ((value u (literal s)).val - 1) =
      ω s * hsSq ((value U (rename Sum.inl (literal s))).val - 1)
    rw [value_rename_joint]
  have hcost : (∑ p, μ p * hsDistance (u p) (v p) ^ 2) =
      ∑ q, bitRealExpect (R.law q) (labelCost R U π q) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hz (g : HaltingLCSExtendTable.Table r) : μ (.inl g) * hsDistance (u (.inl g)) (v (.inl g)) ^ 2 = 0 := by
      rw [distance_sq_eq]
      change μ (.inl g) * hsSq ((U (.inl (.inl g))).val - (U (.inl (.inl g))).val) = _
      simp [hsSq]
    simp only [hz, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro q _
    unfold bitRealExpect labelCost
    apply Finset.sum_congr rfl
    intro j _
    rw [distance_sq_eq]
    rfl
  change (∑ s, ω s * hsDistance (value v (literal s)) 1 ^ 2) ≤
    2 * (∑ s, ω s * hsDistance (value u (literal s)) 1 ^ 2) +
      4 * (5 : ℕ)^2 * (∑ p, μ p * hsDistance (u p) (v p) ^ 2) at h
  rw [hcost] at h
  norm_num at h
  change (∑ s, ω s * hsDistance (value v (literal s)) 1 ^ 2) ≤
    4 * jointMean R B hR literal U + 100 * ∑ q, bitRealExpect (R.law q) (labelCost R U π q)
  linarith only [h, hmean]


end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.parametric_rootMean_eq
#print axioms HaltingLCS.NativeBasisParametricJoint.parametric_replacement
#print axioms HaltingLCS.NativeBasisParametricJoint.default_marker_eq
end

section -- NativeBasisParametricRound

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
open scoped BigOperators Matrix.Norms.Frobenius

/-! Basis-compatible joint rounding with marker control. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY
open CVYBase (Binary hsSq hsSq_nonneg)
open CVYFullRelatorAveraging (occurrences)
open SlofstraSixRows (hsDistance)
open CVY.Weighted
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.LiteralTests (Root distance_sq_eq joined_mean_eq)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : PairRegistry T r hr) (B : Bases T)
variable (hR : ∀ q, HasRationalMass (R.law q))
variable (literal : Trial B r hr → Word (PublicName R))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

theorem round_parametric_roots
    (U : JointName R → unitary (Matrix D D ℂ))
    (hLit : ∀ a, rename (publicInterpret R) (literal a) = word B r hr a)
    (hLoad : ∀ q j, publicLoad R B literal (.inr ⟨q,j⟩) ≤ 10 * (R.law q j).toReal)
    (marks : Finset (Fin T.length))
    (j : Fin (R.width (HaltingLCS.LiteralTests.markerPair r hr)))
    (hj : R.label (HaltingLCS.LiteralTests.markerPair r hr) j =
      HaltingLCS.LiteralTests.firstInclude T (HaltingLCS.DetectingSupport.literalMarker marks))
    (hjMass : (1/4 : ℝ) ≤ (R.law (HaltingLCS.LiteralTests.markerPair r hr) j).toReal) :
    ∃ π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ),
      let C := HaltingLCS.LiteralTests.pairLossConstant r hr
      HaltingLCS.NativeBasisParametricAnalytic.rootMean T r hr (tableAssignment R U)
        (analysisRepr R π) B ≤ (4 + 100 * Fintype.card (Root r hr) * C) * jointMean R B hR literal U ∧
      hsDistance (U (.inl (.inr ⟨HaltingLCS.LiteralTests.markerPair r hr,j⟩)))
        (HaltingLCS.LiteralTests.replacedMarker T r hr marks (analysisRepr R π)) ^ 2 ≤
        (4 * C) * jointMean R B hR literal U := by
  classical
  choose π hπ using actual_pair_stability R B hR literal U
  let C := HaltingLCS.LiteralTests.pairLossConstant r hr
  have H (q : Root r hr) : bitRealExpect (R.law q) (labelCost R U π q) ≤ C * jointMean R B hR literal U :=
    hπ q
  refine ⟨π, ?_, ?_⟩
  · have hs := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => H q)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hscale := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 100)
    apply (parametric_replacement R B hR literal U π hLit hLoad).trans
    calc
      _ ≤ 4 * jointMean R B hR literal U + 100 *
          ((Fintype.card (Root r hr) : ℝ) * (C * jointMean R B hR literal U)) :=
        add_le_add (le_refl _) hscale
      _ = _ := by ring
  · let q := HaltingLCS.LiteralTests.markerPair r hr
    rw [default_marker_eq R marks π j hj, distance_sq_eq]
    change labelCost R U π q j ≤ _
    have hn : 0 ≤ labelCost R U π q j := hsSq_nonneg _
    have hsmall := mul_le_mul_of_nonneg_right hjMass hn
    have hlarge : (R.law q j).toReal * labelCost R U π q j ≤ bitRealExpect (R.law q) (labelCost R U π q) := by
      unfold bitRealExpect
      have hterms (i : Fin (R.width q)) (_ : i ∈ Finset.univ) :
          0 ≤ (R.law q i).toReal * labelCost R U π q i :=
        mul_nonneg ENNReal.toReal_nonneg (show 0 ≤ labelCost R U π q i from hsSq_nonneg _)
      exact Finset.single_le_sum (f := fun i => (R.law q i).toReal * labelCost R U π q i)
        hterms (Finset.mem_univ j)
    have hh := (hsmall.trans hlarge).trans (H q)
    have hm (x : ℝ) : x = 4 * ((1/4 : ℝ) * x) := by ring
    have hc (x y : ℝ) : 4 * (x*y) = (4*x)*y := by ring
    calc
      _ = 4 * ((1/4 : ℝ) * labelCost R U π q j) := hm _
      _ ≤ 4 * (C * jointMean R B hR literal U) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := hc _ _

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.round_parametric_roots
end

section -- NativeUniformSeparation

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1750000
set_option maxRecDepth 3500
open scoped Topology BigOperators Matrix.Norms.Frobenius

/-! Uniform absolute separation for the selected-basis joint
presentation. Native laws are not identified with the default law:
we round using the native law, compare rounded defects by the
basis-transfer bounds, and only then apply the periodic transfer. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Filter Matrix Turing Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY.Weighted
open HaltingLCS.NativeBasisParametricFive HaltingLCS.NormalizedTiling HaltingLCS.DesignatedCorner
open HaltingLCSExtendTable (Table)
open HaltingLCS.LiteralTests (Root markerPair)
open SlofstraSixRows (hsDistance)
open CVYBase (hsSq_nonneg)

noncomputable section

structure NativeLiteralLaw (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
    (marks : Finset (Fin T.length)) where
  registry : PairRegistry T r hr
  bases : Bases T
  rational : ∀ q, HasRationalMass (registry.law q)
  literal : Trial bases r hr → Word (PublicName registry)
  interpret : ∀ a, rename (publicInterpret registry) (literal a) = word bases r hr a
  load : ∀ q j, publicLoad registry bases literal (.inr ⟨q,j⟩) ≤ 10 * (registry.law q j).toReal
  markIndex : Fin (registry.width (markerPair r hr))
  markLabel : registry.label (markerPair r hr) markIndex =
    LiteralTests.firstInclude T (HaltingLCS.DetectingSupport.literalMarker marks)
  markMass : (1/4 : ℝ) ≤ (registry.law (markerPair r hr) markIndex).toReal

structure NativeMarkedBody (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
    (marks : Finset (Fin T.length)) where
  law : NativeLiteralLaw T r hr marks
  dim : ℕ
  dim_pos : 0 < dim
  assign : JointName law.registry → unitary (Matrix (Fin dim) (Fin dim) ℂ)
  marker : 1/2 ≤ hsDistance (assign (.inl (.inr ⟨markerPair r hr,law.markIndex⟩))) 1

structure NativeNonperiodicWitness (r : ℕ) (hr : 4 < r) where
  tiles : Wang.TileSet
  marks : Finset (Fin tiles.length)
  nonperiodic : ¬ HasDesignatedPeriodicTiling tiles marks
  body : NativeMarkedBody tiles r hr marks

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}

def NativeMarkedBody.defect (b : NativeMarkedBody T r hr marks) : ℝ :=
  jointMean b.law.registry b.law.bases b.law.rational b.law.literal b.assign

theorem NativeMarkedBody.defect_nonneg (b : NativeMarkedBody T r hr marks) : 0 ≤ b.defect := by
  unfold NativeMarkedBody.defect
  rw [jointMean_eq]
  exact Finset.sum_nonneg fun a _ => mul_nonneg
    (Rat.cast_nonneg.mpr (jointWeight_pos b.law.registry b.law.bases b.law.rational a).le)
    (hsSq_nonneg _)

def nativeWitnessDefect (w : NativeNonperiodicWitness r hr) : ℝ := w.body.defect

theorem nativeWitnessDefect_nonneg (w : NativeNonperiodicWitness r hr) :
    0 ≤ nativeWitnessDefect w :=
  w.body.defect_nonneg

def nativeWitnessTable (w : NativeNonperiodicWitness r hr) :
    Table r → unitary (Matrix (Fin w.body.dim) (Fin w.body.dim) ℂ) :=
  tableAssignment w.body.law.registry w.body.assign

def nativeWitnessLift (w : NativeNonperiodicWitness r hr) :
    LiteralTests.JN w.tiles r hr w.marks → unitary (Matrix (Fin w.body.dim) (Fin w.body.dim) ℂ) :=
  NativeBasisParametricAnalytic.liftTable w.tiles r hr (nativeWitnessTable w) w.marks

/-- Round the actual native weak solutions, and then transport only
the rounded means to the default analytic realization. -/
theorem rounded_native_witnesses {ω : Filter ℕ}
    (w : ℕ → NativeNonperiodicWitness r hr)
    (hWeak : Tendsto (nativeWitnessDefect ∘ w) ω (𝓝 0)) :
    ∃ π : ∀ i, LiteralTests.PairRepr (D := Fin (w i).body.dim) (w i).tiles r hr,
      Tendsto (fun i => LiteralTests.rootMean (w i).tiles r hr (w i).marks (nativeWitnessLift (w i)) (π i))
        ω (𝓝 0) ∧
      Tendsto (fun i => max 0
        (1 / 4 - hsDistance (LiteralTests.replacedMarker (w i).tiles r hr (w i).marks (π i)) 1 ^ 2))
        ω (𝓝 0) := by
  classical
  have hpoint (i : ℕ) := by
    let b := (w i).body
    letI : Nonempty (Fin b.dim) := ⟨⟨0,b.dim_pos⟩⟩
    exact round_parametric_roots b.law.registry b.law.bases b.law.rational b.law.literal b.assign
      b.law.interpret b.law.load (w i).marks b.law.markIndex b.law.markLabel b.law.markMass
  choose π hπ using hpoint
  let ρ (i : ℕ) : LiteralTests.PairRepr (D := Fin (w i).body.dim) (w i).tiles r hr :=
    analysisRepr (w i).body.law.registry (π i)
  let C := LiteralTests.pairLossConstant r hr
  have hNN (i : ℕ) : 0 ≤ NativeBasisParametricAnalytic.rootMean (w i).tiles r hr
      (nativeWitnessTable (w i)) (ρ i) (w i).body.law.bases := by
    let : Nonempty (Fin (w i).body.dim) := ⟨⟨0,(w i).body.dim_pos⟩⟩
    exact NativeBasisParametricAnalytic.rootMean_nonneg (w i).tiles r hr
      (nativeWitnessTable (w i)) (ρ i) (w i).body.law.bases
  have hNative : Tendsto (fun i => NativeBasisParametricAnalytic.rootMean (w i).tiles r hr
      (nativeWitnessTable (w i)) (ρ i) (w i).body.law.bases) ω (𝓝 0) := by
    refine squeeze_zero hNN (fun i => (hπ i).1) ?_
    simpa only [Function.comp_apply, nativeWitnessDefect, NativeMarkedBody.defect, C, mul_zero] using
      hWeak.const_mul (4 + 100 * Fintype.card (Root r hr) * C)
  refine ⟨ρ, ?_, ?_⟩
  · exact NativeBasisParametricAnalytic.default_mean_tendsto r hr ω
      (fun i => (w i).tiles) (fun i => (w i).body.dim) (fun i => (w i).body.dim_pos)
      (fun i => nativeWitnessTable (w i)) ρ (fun i => (w i).body.law.bases)
      (fun i => (w i).marks) hNative
  · let X (i : ℕ) := (w i).body.assign (.inl (.inr ⟨markerPair r hr, (w i).body.law.markIndex⟩))
    let Y (i : ℕ) := LiteralTests.replacedMarker (w i).tiles r hr (w i).marks (ρ i)
    apply marker_deficit_of_sq_approximation ω (fun i => (w i).body.dim) X Y
      (fun i => (4 * C) * nativeWitnessDefect (w i))
    · simpa only [Function.comp_apply, mul_zero] using hWeak.const_mul (4 * C)
    · exact fun i => (hπ i).2
    · exact Eventually.of_forall fun i => (w i).body.marker

theorem no_native_sequence_of_rounded_periodic
    (Ω : Ultrafilter ℕ) (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hRank : 10^(12 : ℕ) ≤ r) (hPeriodic : RoundedPeriodicTransfer r hr) :
    ¬ ∃ seq : ℕ → NativeNonperiodicWitness r hr,
      Tendsto (nativeWitnessDefect ∘ seq) (Ω : Filter ℕ) (𝓝 0) := by
  rintro ⟨w,hw⟩
  obtain ⟨π,hMean,hMark⟩ := rounded_native_witnesses w hw
  have he := hPeriodic Ω (fun i => (w i).tiles) (fun i => (w i).marks)
    (fun i => (w i).body.dim) (fun i => nativeWitnessLift (w i)) π
    (fun i => (w i).body.dim_pos) hMean hΩ hRank hMark
  obtain ⟨i,hi⟩ := he.exists
  exact (w i).nonperiodic hi

/-- One absolute constant works for all nonperiodic marked tile
inputs, all compatible native laws and all finite dimensions. -/
theorem uniform_native_separation (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : NativeNonperiodicWitness r hr, δ ≤ nativeWitnessDefect w := by
  let Ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hΩ : (Ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  exact LiteralTests.uniform_separation_of_no_refined_sequence nativeWitnessDefect
    nativeWitnessDefect_nonneg (Ω : Filter ℕ) hΩ
    (no_native_sequence_of_rounded_periodic Ω hΩ hRank hPeriodic)

theorem uniform_native_nonhalting_separation (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ b : NativeMarkedBody (compiledTiles M input) r hr (compiledMarks M input), δ ≤ b.defect := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_native_separation hRank hPeriodic
  refine ⟨δ,hδ,?_⟩
  intro Γ Λ _ _ _ _ _ _ _ _ M input hn b
  exact hSep ⟨compiledTiles M input,compiledMarks M input,
    fun hp => hn ((halts_iff_designated_tiling M input).mpr hp),b⟩

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.rounded_native_witnesses
#print axioms HaltingLCS.NativeBasisParametricJoint.no_native_sequence_of_rounded_periodic
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_nonhalting_separation
end

section -- NativeUniformSeparationIndex

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
open scoped BigOperators Matrix.Norms.Frobenius

/-! Reindex the witness matrix dimension, never its native law or its
tagged joint words. This permits arbitrary finite row-solution indices. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix Turing Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.NormalizedTiling HaltingLCS.DesignatedCorner
open HaltingLCS.LiteralTests (Root markerPair monoidHom_value distance_sq_eq)
open TracialIndexReindex
open SlofstraSixRows (hsDistance)

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T r hr marks)
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable (U : JointName A.registry → unitary (Matrix D D ℂ))

/-- Exact invariance of the actual native joined support mean under
matrix index transport. All original weights and labels are unchanged. -/
theorem native_jointMean_reindex (e : D ≃ E) :
    jointMean A.registry A.bases A.rational A.literal (unitaryReindex e ∘ U) =
      jointMean A.registry A.bases A.rational A.literal U := by
  rw [jointMean_eq, jointMean_eq]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  let w := jointWord A.registry A.bases A.literal a
  change CVYBase.hsSq ((value (unitaryReindex e ∘ U) w).val - (1 : BaseRestrictionGap.U E).val) =
    CVYBase.hsSq ((value U w).val - (1 : BaseRestrictionGap.U D).val)
  rw [← distance_sq_eq, ← distance_sq_eq, monoidHom_value]
  have h := hsDistance_reindex e (value U w) 1
  rw [map_one] at h
  rw [h]

theorem native_marker_distance_reindex (e : D ≃ E) :
    hsDistance ((unitaryReindex e ∘ U) (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1 =
      hsDistance (U (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1 := by
  have h := hsDistance_reindex e (U (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1
  rwa [map_one] at h

variable [Nonempty D]

def bodyFromNativeAssignment
    (hMarker : 1/2 ≤ hsDistance (U (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1) :
    NativeMarkedBody T r hr marks where
  law := A
  dim := Fintype.card D
  dim_pos := Fintype.card_pos
  assign := unitaryReindex (Fintype.equivFin D) ∘ U
  marker := (native_marker_distance_reindex A U (Fintype.equivFin D)).symm ▸ hMarker

theorem bodyFromNativeAssignment_defect
    (hMarker : 1/2 ≤ hsDistance (U (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1) :
    (bodyFromNativeAssignment A U hMarker).defect = jointMean A.registry A.bases A.rational A.literal U :=
  native_jointMean_reindex A U (Fintype.equivFin D)

theorem uniform_native_nonhalting_on_finite_indices
    (hRank : 10^(12 : ℕ) ≤ r) (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Γ Λ D₀ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        [Fintype D₀] [DecidableEq D₀] [Nonempty D₀]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ (law : NativeLiteralLaw (compiledTiles M input) r hr (compiledMarks M input))
          (u : JointName law.registry → unitary (Matrix D₀ D₀ ℂ)),
          1/2 ≤ hsDistance (u (.inl (.inr ⟨markerPair r hr,law.markIndex⟩))) 1 →
          δ ≤ jointMean law.registry law.bases law.rational law.literal u := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_native_nonhalting_separation hRank hPeriodic
  refine ⟨δ,hδ,?_⟩
  intro Γ Λ D₀ _ _ _ _ _ _ _ _ _ _ _ M input hn law u hM
  let b := bodyFromNativeAssignment law u hM
  rw [← bodyFromNativeAssignment_defect law u hM]
  exact hSep M input hn b

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.native_jointMean_reindex
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_nonhalting_on_finite_indices
end

section -- NativePackedSoundness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600
open scoped BigOperators Matrix.Norms.Frobenius

/-! The selected-basis native law supplies the exact support weights of
the ceiling-copy base game. Fidelity compares the packed array with
this native layout, never with a different detector's layout. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Filter Matrix Turing Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open QuantumParallelRepetition HaltingLCS.NormalizedTiling HaltingLCS.DesignatedCorner
open HaltingLCS.LocalWeighted HaltingLCS.SerializerValue HaltingLCS.OrderedEmitValue
open ExplicitCompiler
open HaltingLCS.LiteralTests (markerPair supportedWeight_sum distance_sq_eq)
open SlofstraSixRows (hsDistance)

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T r hr marks)

def nativeMarker : Word (JointName A.registry) :=
  [(.inl (.inr ⟨markerPair r hr,A.markIndex⟩),false)]

theorem nativeMarker_length : (nativeMarker A).length = 1 := rfl

theorem nativeMarker_value {G : Type} [Group G] (u : JointName A.registry → G) :
    value u (nativeMarker A) = u (.inl (.inr ⟨markerPair r hr,A.markIndex⟩)) := by
  simp [nativeMarker,value_cons,value_nil]

abbrev NativeRelators := ↥(Set.range (jointWord A.registry A.bases A.literal))

local instance : DecidableEq (JointName A.registry) := Classical.decEq _
local instance : DecidableEq (NativeRelators A) := Classical.decEq _
local instance : Fintype (NativeRelators A) := Fintype.ofFinite _

/-- The packed law keeps input row occurrences distinct. The single
fibre identity is checked before ceiling copying: each repeated input
word contributes its mass to exactly its native semantic support word. -/
structure NativeOccurrencePacket where
  count : ℕ
  relator : Fin count → NativeRelators A
  weight : Fin count → ℚ
  positive : ∀ i, 0 < weight i
  wordMass : ∀ a : NativeRelators A,
    (∑ i, if relator i = a then weight i else 0) =
      supportMass A.registry A.bases A.rational A.literal a

variable (P : NativeOccurrencePacket A)

def nativePresentationWord (i : Fin P.count) : Word (JointName A.registry) := (P.relator i).val

def nativePresentationWeight (i : Fin P.count) : ℚ := P.weight i

theorem nativePresentationWeight_pos (i : Fin P.count) :
    0 < nativePresentationWeight A P i := P.positive i

theorem nativePresentationWeight_total : ∑ i : Fin P.count, nativePresentationWeight A P i = 1 := by
  change ∑ i, P.weight i = _
  calc
    _ = ∑ i : Fin P.count, ∑ a : NativeRelators A, if P.relator i = a then P.weight i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = ∑ a : NativeRelators A, ∑ i : Fin P.count, if P.relator i = a then P.weight i else 0 :=
      Finset.sum_comm
    _ = _ := by
      simp_rw [P.wordMass]
      exact supportedWeight_sum _ _ (jointWeight_total A.registry A.bases A.rational)

theorem nativePresentationWord_length (i : Fin P.count) :
    (nativePresentationWord A P i).length ≤ 5 := by
  change (P.relator i).val.length ≤ 5
  obtain ⟨z,hz⟩ := (P.relator i).property
  rw [← hz]
  exact jointWord_length A.registry A.bases A.literal A.interpret z

/-- The native input occurrence weights, not the coalesced support
weights, determine every ceiling copy and all private row names. -/
def nativeBaseLayout : BaseGame.Layout
    (uniformRow (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P))
    (GlobalVar (nativePresentationWord A P) (nativeMarker A)) :=
  uniformLayout (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P)

local instance : Nonempty (uniformRow (nativePresentationWord A P) (nativeMarker A)
    (nativePresentationWeight A P)) :=
  uniformRowNonempty _ _ _ (nativePresentationWeight_pos A P)

def nativeBaseGame := BaseGame.game (nativeBaseLayout A P)

theorem native_jointMean_as_squared_relators {D : Type} [Fintype D] [DecidableEq D]
    (u : JointName A.registry → unitary (Matrix D D ℂ)) :
    jointMean A.registry A.bases A.rational A.literal u =
      ∑ i : Fin P.count, (nativePresentationWeight A P i : ℝ) *
        hsDistance (value u (nativePresentationWord A P i)) 1 ^ 2 := by
  have hMass (a : NativeRelators A) :
      (supportMass A.registry A.bases A.rational A.literal a : ℝ) =
        ∑ i : Fin P.count, if P.relator i = a then (P.weight i : ℝ) else 0 := by
    rw [← P.wordMass a, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : P.relator i = a <;> simp [h]
  calc
    _ = ∑ a : NativeRelators A, (∑ i : Fin P.count,
        if P.relator i = a then (P.weight i : ℝ) else 0) * hsDistance (value u a.val) 1 ^ 2 := by
      unfold jointMean
      apply Finset.sum_congr rfl
      intro a _
      rw [hMass]
      congr 1
      exact (distance_sq_eq (value u a.val) 1).symm
    _ = ∑ i : Fin P.count, ∑ a : NativeRelators A,
        (if P.relator i = a then (P.weight i : ℝ) else 0) * hsDistance (value u a.val) 1 ^ 2 := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [nativePresentationWord, nativePresentationWeight, ite_mul]

def NativeAssignmentGap (δ : ℝ) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (u : JointName A.registry → unitary (Matrix D D ℂ)),
    1/2 ≤ hsDistance (u (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1 →
    δ ≤ jointMean A.registry A.bases A.rational A.literal u

theorem nativeMeanSeparation_from_assignment_gap (δ : ℝ) (hSep : NativeAssignmentGap A δ) :
    MeanSeparation (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P) δ := by
  intro m N hN U hM
  obtain ⟨i,hi⟩ := hN
  let : Nonempty ↥N := ⟨⟨i,hi⟩⟩
  rw [← native_jointMean_as_squared_relators A P U]
  exact hSep U ((nativeMarker_value A U) ▸ hM)

theorem native_base_value_gap (δ : ℝ) (hδ : 0 < δ) (hSep : NativeAssignmentGap A δ) :
    0 < localGap (uniformBound 5) δ / 2 ∧
      entangledValue (nativeBaseGame A P) ≤ 1 - localGap (uniformBound 5) δ / 2 := by
  have h := local_uniform_soundness (nativePresentationWord A P) (nativeMarker A)
    (nativePresentationWeight A P) (nativePresentationWeight_pos A P) (nativePresentationWeight_total A P)
    δ hδ (nativeMeanSeparation_from_assignment_gap A P δ hSep) 5 (nativePresentationWord_length A P)
    ((nativeMarker_length A).le.trans (by decide : 1 ≤ 5))
  exact ⟨div_pos h.1 (by norm_num),h.2.2⟩

theorem uniform_native_nonhalting_base_gap (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ (law : NativeLiteralLaw (compiledTiles M input) r hr (compiledMarks M input))
          (packet : NativeOccurrencePacket law), gap ≤ 1 - entangledValue (nativeBaseGame law packet) := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_native_nonhalting_on_finite_indices hRank hPeriodic
  let gap := localGap (uniformBound 5) δ / 2
  refine ⟨gap,div_pos (localGap_pos _ (uniformBound_positive 5) δ hδ) (by norm_num),?_⟩
  intro Γ Λ _ _ _ _ _ _ _ _ M input hn law packet
  have h := (native_base_value_gap law packet δ hδ
    (fun u hu => hSep M input hn law u hu)).2
  change entangledValue (nativeBaseGame law packet) ≤ 1 - gap at h
  linarith only [h]

/-- A single repetition count works across all actual native laws
and all nonhalting normalized inputs. -/
theorem uniform_native_packed_soundness_9135 (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ (law : NativeLiteralLaw (compiledTiles M input) r hr (compiledMarks M input))
          (packet : NativeOccurrencePacket law) (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]
          (F : FullFidelity (nativeBaseLayout law packet) rows B),
          entangledValue (emittedGame rows B F.fit F.sorted k) ≤ (9135 / 10000 : ℝ) := by
  obtain ⟨gap,hgap,hBase⟩ := uniform_native_nonhalting_base_gap hRank hPeriodic
  obtain ⟨k,hk,hAmp⟩ := uniform_literal_comparison_9135_of_base_gap gap hgap
  refine ⟨k,hk,?_⟩
  intro Γ Λ _ _ _ _ _ _ _ _ M input hn law packet rows B _ F
  apply hAmp rows B F.fit F.sorted
  rw [F.value_eq]
  exact hBase M input hn law packet

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.native_base_value_gap
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_packed_soundness_9135
end

section -- NativePackedActiveSoundness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
open scoped BigOperators

/-! Dense name compaction may remove dormant variables. On the support
of the question law use the existing LiveRelabel transport, then extend
Alice's compact answer by false bits (the established POVM pushforward). -/
namespace HaltingLCS.NativePackedActive

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition BaseGame
open ExplicitCompiler ConcreteBaseLayout

noncomputable section

section Value
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
variable [DecidableEq V] [DecidableEq W] [Nonempty X] [Nonempty Y]
variable (L : Layout X V) (R : Layout Y W) (row : X ≃ Y) (name : V ↪ W)
variable (hs : ∀ i, (L.support i).map name = R.support (row i))
variable (hb : ∀ i, L.rhs i = R.rhs (row i))

include hs in
private theorem mapped_mem (i : X) (v : V) :
    name v ∈ R.support (row i) ↔ v ∈ L.support i := by
  rw [← hs i]
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp h
    exact name.injective he ▸ hw
  · exact fun h => Finset.mem_map.mpr ⟨v,h,rfl⟩

variable [Nonempty V]

private def zeroExtend (a : V → Bool) (w : W) : Bool := by
  classical
  exact if w ∈ Set.range name then a (Function.invFun name w) else false

private theorem zeroExtend_apply_image (a : V → Bool) (v : V) :
    zeroExtend name a (name v) = a v := by
  rw [zeroExtend, ite_eq_left (Set.mem_range_self v), Function.leftInverse_invFun name.injective v]

include hs hb in
private theorem zeroExtend_legal (i : X) (a : V → Bool) :
    legal R (row i) (zeroExtend name a) ↔ legal L i a := by
  have hp : (∏ v ∈ R.support (row i), intSign (zeroExtend name a v)) =
      ∏ v ∈ L.support i, intSign (a v) := by
    rw [← hs i, Finset.prod_map]
    simp only [zeroExtend_apply_image]
  rw [legal, legal, hp, ← hb i]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h v hv
    rw [← zeroExtend_apply_image name a v]
    exact h (name v) fun hv' => hv ((mapped_mem L R row name hs i v).mp hv')
  · intro h w hw
    by_cases he : w ∈ Set.range name
    · obtain ⟨v,rfl⟩ := he
      rw [zeroExtend_apply_image]
      exact h v fun hv => hw ((mapped_mem L R row name hs i v).mpr hv)
    · simp [zeroExtend, he]

include hs in
private theorem compact_weight (i : X) (v : V) :
    (game R).questionWeight (row i) (name v) = (game L).questionWeight i v := by
  change (mass R (row i) (name v) : ℝ) = (mass L i v : ℝ)
  have hc : (R.support (row i)).card = (L.support i).card := by
    rw [← hs i, Finset.card_map]
  simp only [mass_real, mapped_mem L R row name hs i v, hc, ← Fintype.card_congr row]

private def expandedQuestionGame : Game Y W (V → Bool) Bool where
  questionWeight := (game R).questionWeight
  weight_nonneg := (game R).weight_nonneg
  weight_normalized := (game R).weight_normalized
  predicate y w a b := accept R y w (zeroExtend name a) b

include hs hb in
private def activeQuestions :
    LiveVerifierQuestionValue.LiveRelabel (game L) (expandedQuestionGame R name) where
  forwardX := row
  forwardY := name
  backX := row.symm
  backY := Function.invFun name
  left_inv i v _ := ⟨row.symm_apply_apply i,Function.leftInverse_invFun name.injective v⟩
  right_inv y w h := by
    have hw : w ∈ R.support y := incidence_of_weight_pos R h
    have he : R.support y = (L.support (row.symm y)).map name := by
      rw [hs, row.apply_symm_apply]
    rw [he] at hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨row.apply_symm_apply y,congrArg name (Function.leftInverse_invFun name.injective v)⟩
  forward_weight i v _ := compact_weight L R row name hs i v
  back_weight y w h := by
    have hw : w ∈ R.support y := incidence_of_weight_pos R h
    have he : R.support y = (L.support (row.symm y)).map name := by
      rw [hs, row.apply_symm_apply]
    rw [he] at hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
    have hh := (compact_weight L R row name hs (row.symm y) v).symm
    rw [row.apply_symm_apply] at hh
    change (game L).questionWeight (row.symm y) (Function.invFun name (name v)) =
      (game R).questionWeight y (name v)
    rwa [Function.leftInverse_invFun name.injective v]
  pred i v _ a b := by
    change accept R (row i) (name v) (zeroExtend name a) b = accept L i v a b
    unfold accept
    simp only [mapped_mem L R row name hs i v, zeroExtend_legal L R row name hs hb i a,
      zeroExtend_apply_image]

omit [Nonempty V] in
include hs hb in
/-- Removing dormant variable names and using the active-name
embedding cannot raise the unrestricted entangled value. -/
theorem layout_value_le_live :
    entangledValue (game L) ≤ entangledValue (game R) := by
  let x : X := Classical.choice inferInstance
  let : Nonempty V := by
    obtain ⟨v,_⟩ := L.nonempty x
    exact ⟨v⟩
  have h := LiveVerifierQuestionValue.value_eq (activeQuestions L R row name hs hb)
  rw [h]
  exact OutcomeLegalize.value_le (G := expandedQuestionGame R name) (H := game R)
    (fun _ => zeroExtend name) (fun _ b => b) rfl (fun _ _ _ _ _ hp => hp)

end Value

section Fidelity
variable {Y W : Type} [Fintype Y] [Fintype W] [DecidableEq W] [Nonempty Y]
variable (source : Layout Y W)
variable (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]

/-- Typed support and RHS correspondence for the actual compact array.
Only active names need be embedded back into the source layout. -/
structure ActiveFidelity where
  fit : Fits rows B
  sorted : Sorted rows
  rowEquiv : Fin rows.size ≃ Y
  nameEmbedding : Fin B ↪ W
  support_eq (i : Fin rows.size) :
    ((layout rows B fit sorted).support i).map nameEmbedding = source.support (rowEquiv i)
  rhs_eq (i : Fin rows.size) : (layout rows B fit sorted).rhs i = source.rhs (rowEquiv i)

theorem ActiveFidelity.value_le (F : ActiveFidelity source rows B) :
    entangledValue (game (layout rows B F.fit F.sorted)) ≤ entangledValue (game source) :=
  layout_value_le_live _ _ F.rowEquiv F.nameEmbedding F.support_eq F.rhs_eq

end Fidelity
end
end HaltingLCS.NativePackedActive

namespace HaltingLCS.NativeBasisParametricJoint

open Filter Turing Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingLCS.NormalizedTiling HaltingLCS.LocalWeighted HaltingLCS.NativePackedActive
open HaltingLCS.OrderedEmitValue ExplicitCompiler

noncomputable section

variable {r : ℕ} {hr : 4 < r}
variable {T : Wang.TileSet} {marks : Finset (Fin T.length)}

local instance (A : NativeLiteralLaw T r hr marks) : DecidableEq (JointName A.registry) :=
  Classical.decEq _
local instance (A : NativeLiteralLaw T r hr marks) : DecidableEq (NativeRelators A) :=
  Classical.decEq _
local instance (A : NativeLiteralLaw T r hr marks) : Fintype (NativeRelators A) :=
  Fintype.ofFinite _
local instance (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A) :
    Nonempty (uniformRow (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P)) :=
  uniformRowNonempty _ _ _ (nativePresentationWeight_pos A P)

theorem uniform_native_active_packed_soundness_9135 (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ (law : NativeLiteralLaw (compiledTiles M input) r hr (compiledMarks M input))
          (packet : NativeOccurrencePacket law) (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]
          (F : ActiveFidelity (nativeBaseLayout law packet) rows B),
          entangledValue (emittedGame rows B F.fit F.sorted k) ≤ (9135 / 10000 : ℝ) := by
  obtain ⟨gap,hgap,hBase⟩ := uniform_native_nonhalting_base_gap hRank hPeriodic
  obtain ⟨k,hk,hAmp⟩ := uniform_literal_comparison_9135_of_base_gap gap hgap
  refine ⟨k,hk,?_⟩
  intro Γ Λ _ _ _ _ _ _ _ _ M input hn law packet rows B _ F
  apply hAmp rows B F.fit F.sorted
  have h₀ := (hBase M input hn law packet).trans (sub_le_sub_left F.value_le 1)
  exact h₀

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativePackedActive.layout_value_le_live
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_active_packed_soundness_9135
end

section -- NativePackedOccurrenceFidelity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
open scoped BigOperators

/-! Construct the soundness packet from an actual serialized occurrence
list, using the indicator expectations of the existing weighted join.
List indices are kept as-is, including repeated spelled words. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.NativeCodeWeightedJoin (Rows WeightedRow expect)

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T r hr marks)
variable (rows : Rows (JointName A.registry))

local instance : DecidableEq (Word (JointName A.registry)) := Classical.decEq _
local instance : DecidableEq (NativeRelators A) := Classical.decEq _

def wordIndicator (a : NativeRelators A) (w : Word (JointName A.registry)) : ℚ :=
  if w = a.val then 1 else 0

variable
    (hPositive : ∀ i : Fin rows.length, 0 < HaltingLCS.NativeCodeWeightedJoin.value (rows.get i))
    (hCoverage : ∀ i : Fin rows.length,
      (rows.get i).1 ∈ Set.range (jointWord A.registry A.bases A.literal))
    (hIndicator : ∀ a : NativeRelators A, expect (wordIndicator A a) rows =
      supportMass A.registry A.bases A.rational A.literal a)

include hIndicator in
/-- The exact list-level law certificate yields the occurrence data
used by the typed gadget layout. -/
def packedOccurrencePacket : NativeOccurrencePacket A where
  count := rows.length
  relator i := ⟨(rows.get i).1,hCoverage i⟩
  weight i := HaltingLCS.NativeCodeWeightedJoin.value (rows.get i)
  positive := hPositive
  wordMass a := by
    have hform : List.ofFn (fun i : Fin rows.length =>
      HaltingLCS.NativeCodeWeightedJoin.value (rows.get i) * wordIndicator A a (rows.get i).1) =
      rows.map (fun x => HaltingLCS.NativeCodeWeightedJoin.value x * wordIndicator A a x.1) := by
      let f (x : WeightedRow (JointName A.registry)) :=
        HaltingLCS.NativeCodeWeightedJoin.value x * wordIndicator A a x.1
      calc
        _ = (List.ofFn rows.get).map f := (List.map_ofFn (f := rows.get) (g := f)).symm
        _ = _ := by rw [List.ofFn_get]
    have hh := hIndicator a
    unfold expect at hh
    rw [← hform, List.sum_ofFn] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i _
    have he : (⟨(rows.get i).1,hCoverage i⟩ : NativeRelators A) = a ↔ (rows.get i).1 = a.val :=
      Subtype.ext_iff
    by_cases h : (rows.get i).1 = a.val
    · have hh' := he.mpr h
      rw [ite_eq_left hh', wordIndicator, ite_eq_left h, mul_one]
    · have hh' : ¬ (⟨(rows.get i).1,hCoverage i⟩ : NativeRelators A) = a :=
        fun h' => h (he.mp h')
      rw [ite_eq_right hh', wordIndicator, ite_eq_right h, mul_zero]

theorem packedOccurrencePacket_word (i : Fin rows.length) :
    nativePresentationWord A (packedOccurrencePacket A rows hPositive hCoverage hIndicator) i =
      (rows.get i).1 := rfl

theorem packedOccurrencePacket_weight (i : Fin rows.length) :
    nativePresentationWeight A (packedOccurrencePacket A rows hPositive hCoverage hIndicator) i =
      HaltingLCS.NativeCodeWeightedJoin.value (rows.get i) := rfl

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.packedOccurrencePacket
#print axioms HaltingLCS.NativeBasisParametricJoint.packedOccurrencePacket_word
#print axioms HaltingLCS.NativeBasisParametricJoint.packedOccurrencePacket_weight
end

section -- NativeCopiedRowFidelity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3500
open scoped BigOperators

/-! Exact literal copies of a weighted row list. Matching rational
values suffices for matching integer ceiling multiplicities; neither the
numerator encoding nor the row spelling is silently normalized. -/
namespace HaltingLCS.NativePackedActive

open Matrix Finset Papers.LowTotalDegree.BCSHalting
open ExplicitCompiler ConcreteBaseLayout SortedBaseRows WeightedRowCopy

noncomputable section

theorem copies_congr_realValue (n : ℕ) (p q : Weight) (hp : 0 < p.den) (hq : 0 < q.den)
    (h : Weight.realValue p = Weight.realValue q) : copies n p = copies n q := by
  have hc (w : Weight) (hw : 0 < w.den) (c : ℕ) :
      copies n w ≤ c ↔ (n : ℝ) * Weight.realValue w ≤ (c : ℝ) := by
    have hd : 0 < (w.den : ℝ) := by exact_mod_cast hw
    rw [copies, ceilDiv_le_iff hw, Weight.realValue, ← mul_div_assoc, div_le_iff₀ hd,
      mul_comm (c : ℝ)]
    exact_mod_cast (Iff.rfl : n * w.num ≤ w.den * c ↔ n * w.num ≤ w.den * c)
  apply le_antisymm
  · apply (hc p hp _).mpr
    rw [h]
    exact (hc q hq _).mp le_rfl
  · apply (hc q hq _).mpr
    rw [← h]
    exact (hc p hp _).mp le_rfl

section Copies

variable {X V : Type} [Fintype X]
variable (source : BaseGame.Layout X V) (weight : X → Weight)
variable (rs : List (BaseRow × Weight)) (B : ℕ)

structure WeightedActiveFidelity where
  rowEquiv : Fin rs.length ≃ X
  nameAt : Fin B ↪ V
  payload (i : Fin rs.length) :
    ∃ a b c : Fin B,
      (rs.get i).1 = ⟨a.val,b.val,c.val,source.rhs (rowEquiv i)⟩ ∧
      ({a,b,c} : Finset (Fin B)).map nameAt = source.support (rowEquiv i)
  width (x : X) : (source.support x).card = 3
  denominator_pos (i : Fin rs.length) : 0 < (rowWeight rs i).den
  source_denominator_pos (x : X) : 0 < (weight x).den
  mass (i : Fin rs.length) : Weight.realValue (rowWeight rs i) = Weight.realValue (weight (rowEquiv i))

def literalCopyArray : Array BaseRow := (uniformize rs).toArray

def literalCopyAt (i : Fin (literalCopyArray rs).size) :
    Occurrence (WeightedRowCopy.multiplicity (rowWeight rs)) :=
  literalEquiv rs (i.cast (by simp [literalCopyArray]))

theorem literalCopyArray_row (i : Fin (literalCopyArray rs).size) :
    (literalCopyArray rs).getD i.val default = (rs.get (literalCopyAt rs i).1).1 := by
  have hi : i.val < (uniformize rs).length := by simpa [literalCopyArray] using i.isLt
  have h := literal_row rs (⟨i.val,hi⟩ : Fin (uniformize rs).length)
  have hg : (literalCopyArray rs).getD i.val default = (uniformize rs)[i.val] := by
    change (uniformize rs).toArray.getD i.val default = _
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_eq_getElem hi, Option.getD_some]
  exact hg.trans h

variable {source weight rs B}
variable (F : WeightedActiveFidelity source weight rs B)
include F

theorem WeightedActiveFidelity.copies_eq (i : Fin rs.length) :
    WeightedRowCopy.multiplicity (rowWeight rs) i = WeightedRowCopy.multiplicity weight (F.rowEquiv i) := by
  unfold WeightedRowCopy.multiplicity
  rw [Fintype.card_congr F.rowEquiv]
  exact copies_congr_realValue _ _ _ (F.denominator_pos i)
    (F.source_denominator_pos (F.rowEquiv i)) (F.mass i)

def WeightedActiveFidelity.copyEquiv :
    Fin (literalCopyArray rs).size ≃ Occurrence (WeightedRowCopy.multiplicity weight) :=
  ((finCongr (by simp [literalCopyArray])).trans (literalEquiv rs)).trans
    (Equiv.sigmaCongr F.rowEquiv fun i => finCongr (F.copies_eq i))

theorem WeightedActiveFidelity.copy_payload (i : Fin (literalCopyArray rs).size) :
    ∃ a b c : Fin B,
      (literalCopyArray rs).getD i.val default = ⟨a.val,b.val,c.val,source.rhs (F.copyEquiv i).1⟩ ∧
      ({a,b,c} : Finset (Fin B)).map F.nameAt = source.support (F.copyEquiv i).1 := by
  change ∃ a b c : Fin B,
      (literalCopyArray rs).getD i.val default =
        ⟨a.val,b.val,c.val,source.rhs (F.rowEquiv (literalCopyAt rs i).1)⟩ ∧
      ({a,b,c} : Finset (Fin B)).map F.nameAt = source.support (F.rowEquiv (literalCopyAt rs i).1)
  rw [literalCopyArray_row]
  exact F.payload (literalCopyAt rs i).1

theorem WeightedActiveFidelity.copy_fit : Fits (literalCopyArray rs) B := by
  intro i
  obtain ⟨a,b,c,he,_⟩ := F.copy_payload i
  change ((literalCopyArray rs).getD i.val default).a < B ∧
    ((literalCopyArray rs).getD i.val default).b < B ∧ ((literalCopyArray rs).getD i.val default).c < B
  rw [he]
  exact ⟨a.isLt,b.isLt,c.isLt⟩

omit F in
private theorem three_fin_distinct {B : ℕ} (a b c : Fin B)
    (hcard : ({a,b,c} : Finset (Fin B)).card = 3) :
    a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val := by
  have hne (x y : Fin B) : ({x,y} : Finset (Fin B)).card ≠ 3 := by
    rcases card_pair_eq_one_or_two (a := x) (b := y) with hp | hp <;> omega
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have h' : a = b := Fin.ext h
    subst b
    exact hne a c (by simpa using hcard)
  · have h' : a = c := Fin.ext h
    subst c
    have hs : ({a,b,a} : Finset (Fin B)) = {a,b} := by ext z; simp [or_comm]
    rw [hs] at hcard
    exact hne a b hcard
  · have h' : b = c := Fin.ext h
    subst c
    exact hne a b (by simpa using hcard)

theorem WeightedActiveFidelity.copy_distinct :
    ∀ j : ℕ, j < (literalCopyArray rs).size →
      ((literalCopyArray rs).getD j default).Distinct := by
  intro j hj
  obtain ⟨a,b,c,he,hS⟩ := F.copy_payload ⟨j,hj⟩
  rw [he]
  apply three_fin_distinct
  rw [← card_map (f := F.nameAt), hS]
  exact F.width _

theorem WeightedActiveFidelity.copy_support (i : Fin (literalCopyArray rs).size) :
    (Finset.univ.image (varAt (literalCopyArray rs) B F.copy_fit i)).map F.nameAt =
      source.support (F.copyEquiv i).1 := by
  obtain ⟨a,b,c,he,hS⟩ := F.copy_payload i
  have ha : varAt (literalCopyArray rs) B F.copy_fit i 0 = a := by
    apply Fin.ext
    simp [varAt,boardVar,he]
  have hb : varAt (literalCopyArray rs) B F.copy_fit i 1 = b := by
    apply Fin.ext
    simp [varAt,boardVar,he]
  have hc : varAt (literalCopyArray rs) B F.copy_fit i 2 = c := by
    apply Fin.ext
    simp [varAt,boardVar,he]
  have hImage : Finset.univ.image (varAt (literalCopyArray rs) B F.copy_fit i) = {a,b,c} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp [ha,hb,hc]
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0,ha⟩
      · exact ⟨1,hb⟩
      · exact ⟨2,hc⟩
  rw [hImage]
  exact hS

theorem WeightedActiveFidelity.copy_rhs (i : Fin (literalCopyArray rs).size) :
    ((literalCopyArray rs).getD i.val default).rhs = source.rhs (F.copyEquiv i).1 := by
  obtain ⟨_,_,_,he,_⟩ := F.copy_payload i
  exact congrArg BaseRow.rhs he

/-- Reuse the existing positive serializer proof, including its checked
handling of within-row sorting. -/
def WeightedActiveFidelity.copiedPositive :
    HaltingLCS.Positive.PositiveSerializerFidelity (copied source (WeightedRowCopy.multiplicity weight))
      (sortAll (literalCopyArray rs)) B :=
  HaltingLCS.Positive.serializerFidelity_of_raw _ _ B F.copy_fit F.copy_distinct
    F.copyEquiv F.nameAt F.copy_support F.copy_rhs

/-- The positive fidelity's row function is in fact the literal copied
row equivalence. The name map remains an injection, not a bijection. -/
def WeightedActiveFidelity.copiedActive :
    ActiveFidelity (copied source (WeightedRowCopy.multiplicity weight)) (sortAll (literalCopyArray rs)) B := by
  let g := F.copiedPositive
  let e := (finCongr (sortAll_size (literalCopyArray rs))).trans F.copyEquiv
  exact ⟨g.fit,g.sorted,e,g.nameAt,g.support_eq,g.rhs_eq⟩

theorem WeightedActiveFidelity.copied_positive_solution (k : ℕ)
    (hRaw : Nonempty (Fin (literalCopyArray rs).size))
    (h : ∃ m, 0 < m ∧ Nonempty (BaseGame.OperatorSolution (copied source (WeightedRowCopy.multiplicity weight)) m)) :
    ∃ m, 0 < m ∧ Nonempty (HaltingLCS.Positive.LiteralSolution (orderedEmit (literalCopyArray rs) k) m) := by
  let : Nonempty (Fin (sortAll (literalCopyArray rs)).size) :=
    ⟨(finCongr (sortAll_size (literalCopyArray rs))).symm (Classical.choice hRaw)⟩
  exact HaltingLCS.Positive.serializer_literal_solution_of_base_operator F.copiedPositive k h

end Copies

end
end HaltingLCS.NativePackedActive

#print axioms HaltingLCS.NativePackedActive.copies_congr_realValue
#print axioms HaltingLCS.NativePackedActive.WeightedActiveFidelity.copiedActive
#print axioms HaltingLCS.NativePackedActive.WeightedActiveFidelity.copied_positive_solution
end

section -- NativePackedActualSoundness

set_option autoImplicit false

/-! Discharge the explicitly typed periodic transfer using the actual
selected-corner theorem, at the native compiler's fixed rank. -/
namespace HaltingLCS.NativeBasisParametricJoint

open HaltingLCS.NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)

theorem actual_rounded_periodic_transfer (r : ℕ) (hr : 4 < r) :
    RoundedPeriodicTransfer r hr := by
  intro Ω T mark dim U π hd hMean hΩ hRank hMarker
  exact LiteralTests.actual_rounded_periodic Ω T r hr mark dim U π hd hMean hΩ hRank hMarker

set_option linter.defProp false in
def native_actual_packed_soundness_9135 :=
  uniform_native_packed_soundness_9135 (r := manuscriptRank) (hr := manuscriptRank_gt)
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
    (actual_rounded_periodic_transfer manuscriptRank manuscriptRank_gt)

set_option linter.defProp false in
def native_actual_active_packed_soundness_9135 :=
  uniform_native_active_packed_soundness_9135 (r := manuscriptRank) (hr := manuscriptRank_gt)
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
    (actual_rounded_periodic_transfer manuscriptRank manuscriptRank_gt)

end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.native_actual_packed_soundness_9135
#print axioms HaltingLCS.NativeBasisParametricJoint.native_actual_active_packed_soundness_9135
end

section -- NativeCompactLiteralFidelity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
set_option quotPrecheck false

/-! Instantiate the copied-row fidelity with the actual weighted compact
gadget rows. The checked compact row theorem supplies active name
indices, row payloads and rational masses; the existing ordered codec
is used unchanged. -/
namespace HaltingLCS.NativeLocalTemplates

open Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LocalWeighted HaltingLCS.NativePackedActive
open HaltingLCS.NativeOrderedEmitter HaltingLCS.NativeRowSyntax
open HaltingLCS.WeightedRowCopy
open HaltingLCS.ExplicitCompiler (BaseRow)
open HaltingLCS.SortedBaseRows (sortAll orderedEmit)

noncomputable section

variable (L : ℕ) (x : SignedInput)
variable (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L)
variable (hs : 4 * x.2.length + 3 ≤ L)

local notation "rs" => compileSigned L x
local notation "cr" => compactRows (compileSigned L x)
local notation "br" => originalWeightedRows (compactRows (compileSigned L x))
local notation "B" => (usedNames (compileSigned L x)).length
local notation "D" => HaltingLCS.LocalWeighted.layout (signedRels x) x.2
local notation "ν" => fun q => ratMass (signedMass x q)
local notation "w" => copyWeight (signedRels x) x.2 ν

/-- Read the decoded row and unchanged executable mass at the same list
index, rather than matching a later row by its spelled word. -/
private theorem decodedWeighted_get (i : Fin (br).length) :
    let j : Fin (cr).length := i.cast (List.length_map _)
    (br).get i = (decodeBase ((cr).get j).1,
      ⟨((cr).get j).2.1,((cr).get j).2.2⟩) := by
  let j : Fin (cr).length := i.cast (List.length_map _)
  change (originalWeightedRows cr)[i.val] =
    (decodeBase ((cr).get j).1,⟨((cr).get j).2.1,((cr).get j).2.2⟩)
  simp only [originalWeightedRows, List.getElem_map, List.get_eq_getElem]
  rfl

include h hs

/-- The gadget's weighted row theorem gives a typed active-name
certificate for each literal weighted occurrence. -/
def nativeCompactWeightedFidelity
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (hPos : ∀ i, 0 < ν i) :
    WeightedActiveFidelity D w br B where
  rowEquiv := (finCongr (List.length_map _)).trans (nativeCompactRowEquiv L x h hs)
  nameAt := nativeActiveNameAt L x h hs
  payload i := by
    let j : Fin (cr).length := i.cast (List.length_map _)
    obtain ⟨a,b,c,rhs,mass,he,hSupport,hRhs,_⟩ := nativeCompactRow_fidelity L x h hs j
    refine ⟨a,b,c,?_,hSupport⟩
    have hw := congrArg Prod.fst (decodedWeighted_get L x i)
    change ((br).get i).1 = ⟨a.val,b.val,c.val,(D).rhs (nativeCompactRowEquiv L x h hs j)⟩
    exact hw.trans ((congrArg (fun p : NumRow × Weight => decodeBase p.1) he).trans
      (congrArg (fun z => (⟨a.val,b.val,c.val,z⟩ : BaseRow)) hRhs))
  width := HaltingLCS.LocalWeighted.support_card (signedRels x) x.2
  denominator_pos i := by
    let j : Fin (cr).length := i.cast (List.length_map _)
    have hv := compactRows_valid rs (compileSigned_valid L x h hs hValid)
      ((cr).get j) (List.get_mem cr j)
    have hw := congrArg Prod.snd (decodedWeighted_get L x i)
    change 0 < (((br).get i).2).den
    rw [hw]
    exact hv.1
  source_denominator_pos := copyWeight_den_pos (signedRels x) x.2 ν
  mass i := by
    let j : Fin (cr).length := i.cast (List.length_map _)
    obtain ⟨a,b,c,rhs,mass,he,hSupport,hRhs,hMass⟩ := nativeCompactRow_fidelity L x h hs j
    have hw := congrArg Prod.snd (decodedWeighted_get L x i)
    change WeightedRowCopy.Weight.realValue (((br).get i).2) =
      WeightedRowCopy.Weight.realValue (w (nativeCompactRowEquiv L x h hs j))
    rw [hw, copyWeight_realValue (signedRels x) x.2 ν hPos]
    have hRat : ratMass ((cr).get j).2 =
        rowWeightRat (signedRels x) x.2 ν (nativeCompactRowEquiv L x h hs j) := by
      rw [he,hMass]
    simpa only [WeightedRowCopy.Weight.realValue, ratMass, Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun q : ℚ => (q : ℝ)) hRat

def nativeCompactCopiedActiveFidelity
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (hPos : ∀ i, 0 < ν i) :
    ActiveFidelity (uniformLayout (signedRels x) x.2 ν)
      (sortAll (literalCopyArray br)) B :=
  (nativeCompactWeightedFidelity L x h hs hValid hPos).copiedActive

def nativeCompactCopiedPositiveFidelity
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (hPos : ∀ i, 0 < ν i) :
    HaltingLCS.Positive.PositiveSerializerFidelity (uniformLayout (signedRels x) x.2 ν)
      (sortAll (literalCopyArray br)) B :=
  (nativeCompactWeightedFidelity L x h hs hValid hPos).copiedPositive

theorem compileCompactFinal_positive_from_operator (k : ℕ)
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (hPos : ∀ i, 0 < ν i)
    (hBase : ∃ m, 0 < m ∧ Nonempty (BaseGame.OperatorSolution
      (uniformLayout (signedRels x) x.2 ν) m)) :
    let rows := orderedEmit (literalCopyArray br) k
    compileCompactFinal L k x = rows.map encodeFinal ∧
      ∃ d, 0 < d ∧ Nonempty (HaltingLCS.Positive.LiteralSolution rows d) := by
  let F := nativeCompactWeightedFidelity L x h hs hValid hPos
  let hN := uniformRowNonempty (signedRels x) x.2 ν hPos
  have hRaw : Nonempty (Fin (literalCopyArray br).size) :=
    ⟨F.copyEquiv.symm (Classical.choice hN)⟩
  exact ⟨compileCompactFinal_exact L k x h hs hValid, F.copied_positive_solution k hRaw hBase⟩

/-- At the semantic source boundary, a weighted occurrence certificate
after digitization suffices to use the same final codec and the same
active-row theorem. The source need not carry the dormant numeric names. -/
theorem compileCompactFinal_exact_with_active_fidelity {Y V : Type} [Fintype Y]
    (source : BaseGame.Layout Y V) (mass : Y → ExplicitCompiler.Weight)
    (F : WeightedActiveFidelity source mass br B)
    (hValid : ∀ y ∈ x.1, ValidMass y.2) (k : ℕ) :
    compileCompactFinal L k x = (orderedEmit (literalCopyArray br) k).map encodeFinal ∧
      Nonempty (ActiveFidelity (copied source (WeightedRowCopy.multiplicity mass))
        (sortAll (literalCopyArray br)) B) :=
  ⟨compileCompactFinal_exact L k x h hs hValid,⟨F.copiedActive⟩⟩

end
end HaltingLCS.NativeLocalTemplates

#print axioms HaltingLCS.NativeLocalTemplates.nativeCompactWeightedFidelity
#print axioms HaltingLCS.NativeLocalTemplates.nativeCompactCopiedActiveFidelity
#print axioms HaltingLCS.NativeLocalTemplates.nativeCompactCopiedPositiveFidelity
#print axioms HaltingLCS.NativeLocalTemplates.compileCompactFinal_positive_from_operator
#print axioms HaltingLCS.NativeLocalTemplates.compileCompactFinal_exact_with_active_fidelity
end

section -- NativeCompactActualCompilerSoundness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

/-! The actual encoded compact compiler shares the very same sorted
occurrence array in the soundness and positive transports. All semantic
data about a decoded weighted list are the explicit typed certificate. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Turing Matrix Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingLCS.NormalizedTiling HaltingLCS.NativeLocalTemplates
open HaltingLCS.NativeOrderedEmitter HaltingLCS.NativeRowEmitter
open HaltingLCS.NativeRowSyntax (encodeFinal)
open HaltingLCS.NativePackedActive HaltingLCS.LocalWeighted HaltingLCS.OrderedEmitValue
open HaltingLCS.NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open HaltingLCS.SortedBaseRows (sortAll orderedEmit)
open ExplicitCompiler

noncomputable section

variable {T : Wang.TileSet} {marks : Finset (Fin T.length)} {r : ℕ} {hr : 4 < r}

local instance (A : NativeLiteralLaw T r hr marks) : DecidableEq (JointName A.registry) :=
  Classical.decEq _

abbrev NativeWeightedLayout (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A) :=
  layout (nativePresentationWord A P) (nativeMarker A)

abbrev NativeCopyWeight (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A) :=
  copyWeight (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P)

local instance (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A) :
    Nonempty (uniformRow (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P)) :=
  uniformRowNonempty _ _ _ (nativePresentationWeight_pos A P)

abbrev NativeCompactRows (L : ℕ) (x : SignedInput) :=
  originalWeightedRows (compactRows (compileSigned L x))

abbrev NativeCompactNames (L : ℕ) (x : SignedInput) := (usedNames (compileSigned L x)).length

/-- This is the structural certificate about the original list of
weighted occurrences, before sorting and literal ceiling expansion. -/
abbrev NativeSemanticCompactFidelity (A : NativeLiteralLaw T r hr marks)
    (P : NativeOccurrencePacket A) (L : ℕ) (x : SignedInput) :=
  WeightedActiveFidelity (NativeWeightedLayout A P) (NativeCopyWeight A P)
    (NativeCompactRows L x) (NativeCompactNames L x)

theorem native_actual_compact_compiler_9135 :
    ∃ k : ℕ, 0 < k ∧
      ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ (law : NativeLiteralLaw (compiledTiles M input) manuscriptRank manuscriptRank_gt
          (compiledMarks M input)) (packet : NativeOccurrencePacket law)
          (L : ℕ) (x : SignedInput)
          (_h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (_hs : 4 * x.2.length + 3 ≤ L)
          (_hValid : ∀ y ∈ x.1, ValidMass y.2)
          (_F : NativeSemanticCompactFidelity law packet L x),
          let raw := literalCopyArray (NativeCompactRows L x)
          ∃ n : Nonempty (Fin (sortAll raw).size), let _ := n
          ∃ G : ActiveFidelity (nativeBaseLayout law packet) (sortAll raw) (NativeCompactNames L x),
            compileCompactFinal L k x = (emit (sortAll raw) k).map encodeFinal ∧
            entangledValue (emittedGame (sortAll raw) (NativeCompactNames L x) G.fit G.sorted k) ≤
              (9135 / 10000 : ℝ) := by
  obtain ⟨k,hk,hSound⟩ := native_actual_active_packed_soundness_9135
  refine ⟨k,hk,?_⟩
  intro Γ Λ _ _ _ _ _ _ _ _ M input hn law packet L x h hs hValid F
  let raw := literalCopyArray (NativeCompactRows L x)
  let G : ActiveFidelity (nativeBaseLayout law packet) (sortAll raw) (NativeCompactNames L x) :=
    F.copiedActive
  let hSource := uniformRowNonempty (nativePresentationWord law packet) (nativeMarker law)
    (nativePresentationWeight law packet) (nativePresentationWeight_pos law packet)
  let n : Nonempty (Fin (sortAll raw).size) := ⟨G.rowEquiv.symm (Classical.choice hSource)⟩
  let _ := n
  refine ⟨n,G,?_,?_⟩
  · exact compileCompactFinal_exact L k x h hs hValid
  · exact hSound M input hn law packet (sortAll raw) (NativeCompactNames L x) G

theorem native_compact_compiler_positive_of_base_operator
    (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A)
    (L k : ℕ) (x : SignedInput) (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L)
    (hs : 4 * x.2.length + 3 ≤ L) (hValid : ∀ y ∈ x.1, ValidMass y.2)
    (F : NativeSemanticCompactFidelity A P L x)
    (hBase : ∃ m, 0 < m ∧ Nonempty (BaseGame.OperatorSolution (nativeBaseLayout A P) m)) :
    let output := orderedEmit (literalCopyArray (NativeCompactRows L x)) k
    compileCompactFinal L k x = output.map encodeFinal ∧
      ∃ m, 0 < m ∧ Nonempty (HaltingLCS.Positive.LiteralSolution output m) := by
  let hSource := uniformRowNonempty (nativePresentationWord A P) (nativeMarker A)
    (nativePresentationWeight A P) (nativePresentationWeight_pos A P)
  let hRaw := Nonempty.intro (F.copyEquiv.symm (Classical.choice hSource))
  exact ⟨compileCompactFinal_exact L k x h hs hValid,F.copied_positive_solution k hRaw hBase⟩

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.native_actual_compact_compiler_9135
#print axioms HaltingLCS.NativeBasisParametricJoint.native_compact_compiler_positive_of_base_operator
end
