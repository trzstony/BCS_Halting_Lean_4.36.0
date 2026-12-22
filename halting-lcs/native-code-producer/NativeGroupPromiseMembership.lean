import NativeGroupPromiseCode
import NativeMarkedPermutationSearch
import NativeGroupPromiseDisjointGeneric

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeGroupPromiseCode
open Matrix Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (value)
open HaltingLCSCodeNamedPresentation (freeWord freeWord_eval)
open NativeCodeScopedTags (Name)
open NativeCodeWeightedJoin (Word renameWord)
open NativeBasisParametricJoint (value_rename_joint value_eq_cvy_eval)
open NativeFinitePresentationAlphabet (Alphabet liftRows liftMarker supportNames)
open NativeHaltingLCSSpecification
open NativeActualRootPackets (RawInput)
open MarkedPresentationEndpoint (FiniteQuotient relatorSet marked quotient_of_assignment quotient_evaluates)
open MarkedPermutationSearch (Cert check)
open SlofstraSixRows (hsDistance)

noncomputable section
attribute [local instance] nameDecEq
local instance (priority := 2000) : BEq Name := instBEqOfDecidableEq
local instance (priority := 2000) : LawfulBEq Name where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

def Accepts (a : InstanceCode) : Prop := ∃ c : Cert, check a c = true

theorem accepts_re : REPred Accepts :=
  MarkedPermutationSearch.re_checked_certificate

def ordinal (x : NativeCodeWeightedJoin.EncodedInput Name) :
    Alphabet x ↪ Fin (supportNames x).length where
  toFun a := ⟨@List.idxOf Name instBEqOfDecidableEq (a : Name) (supportNames x), List.idxOf_lt_length_iff.mpr a.property⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    have ha := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr a.property)
    have hb := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr b.property)
    have e : @List.idxOf Name instBEqOfDecidableEq (a : Name) (supportNames x) = @List.idxOf Name instBEqOfDecidableEq (b : Name) (supportNames x) := congrArg Fin.val h
    have hget := congrArg (fun i : ℕ => (supportNames x)[i]?) e
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr a.property),
      List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr b.property),ha,hb] at hget
    exact Option.some.inj hget

private theorem value_rename_word {I J G : Type} [Group G] (f : I → J) (u : J → G)
    (r : Word I) : value u (renameWord f r) = value (u ∘ f) r := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    obtain ⟨i,b⟩ := l
    change value u ((f i,b) :: renameWord f r) = value (u ∘ f) ((i,b) :: r)
    rw [HaltingGroupWitness.value_cons, HaltingGroupWitness.value_cons, ih]
    rfl

section Generic
variable (X : NativeCodeWeightedJoin.EncodedInput Name)
local notation "rl" => (List.map Prod.fst (liftRows X))
local notation "mkWord" => (liftMarker X)
private theorem ordinal_encodeWord (t : Word (Alphabet X)) :
    MarkedPermutationSearch.encodeWord (renameWord (ordinal X) t) =
      encodeWord (supportNames X, renameWord Subtype.val t) := by
  simp only [MarkedPermutationSearch.encodeWord, renameWord, encodeWord, List.map_map]
  rfl

private theorem rows_restore :
    (rl).map (renameWord Subtype.val) = X.1.map Prod.fst := by
  have h := congrArg (List.map Prod.fst) (NativeFinitePresentationAlphabet.liftRows_restore X)
  simpa only [NativeCodeWeightedJoin.renameRows, NativeCodeWeightedJoin.renameRow, List.map_map,
    Function.comp_def] using h

theorem encodeInstance_eq :
    encodeInstance (supportNames X, X.1.map Prod.fst, X.2) =
      ((supportNames X).length,
        ((rl).map (renameWord (ordinal X))).map MarkedPermutationSearch.encodeWord,
        MarkedPermutationSearch.encodeWord (renameWord (ordinal X) mkWord)) := by
  unfold encodeInstance
  rw [← rows_restore X, ← NativeFinitePresentationAlphabet.liftMarker_restore X]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    exact (ordinal_encodeWord X t.1).symm
  · exact (ordinal_encodeWord X mkWord).symm

private theorem quotient_ordinal_iff :
    FiniteQuotient ((rl).map (renameWord (ordinal X))) (renameWord (ordinal X) mkWord) ↔
      FiniteQuotient rl mkWord := by
  classical
  constructor
  · rintro ⟨G,hG,hF,φ,_,hn⟩
    let : Group G := hG
    let : Finite G := hF
    let u := fun i : Fin (supportNames X).length => φ (PresentedGroup.of i)
    apply quotient_of_assignment rl mkWord (u ∘ ordinal X)
    · intro r hr
      rw [← value_rename_word, quotient_evaluates, marked, PresentedGroup.one_of_mem, map_one]
      exact ⟨_,List.mem_map_of_mem hr,rfl⟩
    · rwa [← value_rename_word, quotient_evaluates]
  · rintro ⟨G,hG,hF,φ,_,hn⟩
    let : Group G := hG
    let : Finite G := hF
    let f : Alphabet X → G := fun i => φ (PresentedGroup.of i)
    let u : Fin (supportNames X).length → G := fun i =>
      if hi : ∃ a, ordinal X a = i then f (Classical.choose hi) else 1
    have hu : u ∘ ordinal X = f := by
      funext a
      change (if hi : ∃ b, ordinal X b = ordinal X a then f (Classical.choose hi) else 1) = f a
      have ha : ∃ b, ordinal X b = ordinal X a := ⟨a,rfl⟩
      rw [dite_eq_left ha]
      exact congrArg f ((ordinal X).injective (Classical.choose_spec ha))
    apply quotient_of_assignment _ _ u
    · intro r hr
      obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hr
      rw [value_rename_word, hu]
      change value (fun i => φ (PresentedGroup.of i)) r' = 1
      rw [quotient_evaluates, marked, PresentedGroup.one_of_mem, map_one]
      exact ⟨r',hr',rfl⟩
    · rw [value_rename_word, hu]
      change value (fun i => φ (PresentedGroup.of i)) mkWord ≠ 1
      rwa [quotient_evaluates]

theorem accepts_emitted_iff :
    Accepts (encodeInstance (supportNames X, X.1.map Prod.fst, X.2)) ↔ FiniteQuotient rl mkWord := by
  rw [encodeInstance_eq, Accepts, MarkedPermutationSearch.check_exists_iff, quotient_ordinal_iff]

def TypedCode (a : InstanceCode) (R : List (Word (Fin a.1))) (m : Word (Fin a.1)) : Prop :=
  a.2 = (R.map MarkedPermutationSearch.encodeWord, MarkedPermutationSearch.encodeWord m)

def Yes (a : InstanceCode) : Prop :=
  ∃ R : List (Word (Fin a.1)), ∃ m : Word (Fin a.1),
    TypedCode a R m ∧ (∀ r ∈ R, r.length ≤ 5) ∧
      (∃ j, m = [(j,false)]) ∧ FiniteQuotient R m

def No (α : ℚ) (a : InstanceCode) : Prop :=
  ∃ R : List (Word (Fin a.1)), ∃ m : Word (Fin a.1),
    TypedCode a R m ∧ (∀ r ∈ R, r.length ≤ 5) ∧
      (∃ j, m = [(j,false)]) ∧ MarkedPresentationEndpoint.TracialObstruction R m α

theorem accepts_of_yes {a : InstanceCode} (ha : Yes a) : Accepts a := by
  obtain ⟨R,m,h,_,_,hq⟩ := ha
  have he : a = (a.1,R.map MarkedPermutationSearch.encodeWord,MarkedPermutationSearch.encodeWord m) :=
    Prod.ext rfl h
  unfold Accepts
  rw [he]
  exact (MarkedPermutationSearch.check_exists_iff R m).2 hq

theorem rejects_of_no {α : ℚ} (hα : 0 ≤ α) {a : InstanceCode} (ha : No α a) : ¬ Accepts a := by
  obtain ⟨R,m,h,_,_,hq⟩ := ha
  have he : a = (a.1,R.map MarkedPermutationSearch.encodeWord,MarkedPermutationSearch.encodeWord m) :=
    Prod.ext rfl h
  unfold Accepts
  rw [he]
  intro hc
  exact HaltingLCS.NativeGroupPromiseDisjointGeneric.group_list_promise_disjoint R m hα
    ((MarkedPermutationSearch.check_exists_iff R m).1 hc) hq


end Generic

variable {nq ns : ℕ}
variable {eq : BinaryPairedPrefix.States ≃ Fin nq}
variable {es : BinaryUniversalPrefix.Tape ≃ Fin ns}
variable (p : RawInput)

local notation "X" => outputData eq es p
local notation "rl" => (List.map Prod.fst (liftRows X))
local notation "mkWord" => liftMarker X

theorem finiteRelators_eq : finiteRelators (eq := eq) (es := es) p = relatorSet rl := by
  ext r
  unfold finiteRelators relatorSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨t.1,List.mem_map_of_mem ht,he⟩
  · rintro ⟨t,ht,he⟩
    obtain ⟨t',ht',rfl⟩ := List.mem_map.mp ht
    exact ⟨t',ht',he⟩

theorem quotient_of_actual
    (h : ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (f : PresentedGroup (finiteRelators (eq := eq) (es := es) p) →* G),
      Function.Surjective f ∧ f (finiteMarker (eq := eq) (es := es) p) ≠ 1) :
    FiniteQuotient rl mkWord := by
  obtain ⟨G,hG,hF,f,_,hf⟩ := h
  let : Group G := hG
  let : Finite G := hF
  let u : Alphabet X → G := fun a => f (PresentedGroup.of a)
  have hv (r : Word (Alphabet X)) :
      value u r = f (PresentedGroup.mk (finiteRelators p) (freeWord r)) := by
    rw [value_eq_cvy_eval, ← freeWord_eval]
    exact (FreeGroup.lift_unique (f.comp (PresentedGroup.mk _)) (fun _ => rfl)).symm
  refine quotient_of_assignment rl mkWord u ?_ (fun h1 => hf ((hv mkWord).symm.trans h1))
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  rw [hv, PresentedGroup.one_of_mem (show freeWord t.1 ∈ finiteRelators p from ⟨t,ht,rfl⟩),map_one]

theorem emitted_promises
    {α : ℚ}
    (hlen : ∀ r ∈ rl, r.length ≤ 5)
    (hm : ∃ j, mkWord = [(j,false)])
    (hpos : halts p → FiniteQuotient rl mkWord)
    (hneg : ¬ halts p → MarkedPresentationEndpoint.TracialObstruction rl mkWord α) :
    (halts p → Yes (emittedCode eq es p)) ∧
      (¬ halts p → No α (emittedCode eq es p)) := by
  change (halts p → Yes (encodeInstance (supportNames X, X.1.map Prod.fst, X.2))) ∧
    (¬halts p → No α (encodeInstance (supportNames X, X.1.map Prod.fst, X.2)))
  rw [encodeInstance_eq X]
  let LT := (rl).map (renameWord (ordinal X))
  let wT := renameWord (ordinal X) mkWord
  have hlen' : ∀ r ∈ LT, r.length ≤ 5 := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    simpa only [renameWord,List.length_map] using hlen t ht
  have hm' : ∃ j, wT = [(j,false)] := by
    obtain ⟨j,hj⟩ := hm
    exact ⟨ordinal X j, by simp [wT,hj,renameWord]⟩
  constructor
  · intro hp
    exact ⟨LT,wT,rfl,hlen',hm',(quotient_ordinal_iff X).2 (hpos hp)⟩
  · intro hp
    refine ⟨LT,wT,rfl,hlen',hm',?_⟩
    intro D _ _ _ u hu
    change hsDistance (value u (renameWord (ordinal X) mkWord)) 1 < 1/2
    rw [value_rename_word]
    apply hneg hp (u ∘ ordinal X)
    intro r hr
    rw [← value_rename_word]
    exact hu _ (List.mem_map_of_mem hr)

end
end HaltingLCS.NativeGroupPromiseCode
#print axioms HaltingLCS.NativeGroupPromiseCode.accepts_re
#print axioms HaltingLCS.NativeGroupPromiseCode.accepts_emitted_iff
