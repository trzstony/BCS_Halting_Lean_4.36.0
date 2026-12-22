import OrderedEmitValue
import NativeRowSyntax
import EmittedOperatorSolution

/-! The theorem's output game is defined from its literal encoded row
list alone. The typed emitter game is only a proof device; its dormant
questions have zero mass and can be removed. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeFinalListGame

open ExplicitCompiler OrderedEmitNames OrderedEmitValue ConcreteBaseLayout
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open ComparisonOperatorCauchy ComparisonRowSampling
open SampledComparisonGame (Answer)
open HaltingLCS.NativeRowSyntax
open scoped BigOperators

def decodeName (v : NameWord) : Name :=
  if v.1 = 0 then .x v.2.1 v.2.2
  else if v.1 = 1 then .d v.2.1 v.2.2 else .y v.2.1 v.2.2

def decode (r : FinalWord) : FinalRow :=
  ⟨decodeName r.1,decodeName r.2.1,decodeName r.2.2.1,r.2.2.2⟩

@[simp] theorem decodeName_encode (v : Name) : decodeName (encodeName v) = v := by
  cases v <;> rfl

@[simp] theorem decode_encode (r : FinalRow) : decode (encodeFinal r) = r := by
  cases r
  simp only [decode,encodeFinal,decodeName_encode]

theorem encodeName_injective : Function.Injective encodeName :=
  Function.LeftInverse.injective decodeName_encode

theorem encodedRow_distinct (base : Array BaseRow) (k : ℕ)
    (row : FinalWord) (hm : row ∈ (emit base k).map encodeFinal) :
    row.1 ≠ row.2.1 ∧ row.1 ≠ row.2.2.1 ∧ row.2.1 ≠ row.2.2.1 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨inc,h,s,_,_,_,_,rfl⟩ := mem_emit_iff.mp hr
  obtain ⟨h₁,h₂,h₃⟩ := comparisonRow_distinct base inc h s
  exact ⟨fun h => h₁ (encodeName_injective h),
    fun h => h₂ (encodeName_injective h),fun h => h₃ (encodeName_injective h)⟩

/-- The name prefix is part of the explicitly written variable name.
It is not a separately communicated slot. -/
def ValidEncodedRow (row : FinalWord) : Prop :=
    row.1.1 = 0 ∧ row.2.1.1 = 1 ∧ row.2.2.1.1 = 2

theorem encodedRow_valid (base : Array BaseRow) (k : ℕ)
    (row : FinalWord) (hm : row ∈ (emit base k).map encodeFinal) : ValidEncodedRow row := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨inc,h,s,_,_,_,_,rfl⟩ := mem_emit_iff.mp hr
  exact ⟨rfl,rfl,rfl⟩

theorem ValidEncodedRow.distinct (row : FinalWord) (h : ValidEncodedRow row) :
    row.1 ≠ row.2.1 ∧ row.1 ≠ row.2.2.1 ∧ row.2.1 ≠ row.2.2.1 := by
  rcases h with ⟨h₀,h₁,h₂⟩
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  all_goals have he := congrArg Prod.fst e; omega

def nameSlot : Name → Fin 3
  | .x .. => 0
  | .d .. => 1
  | .y .. => 2

theorem variableCode_nameSlot {M B k : ℕ} (v : TypedKey M B k) :
    nameSlot (variableCode v) = ComparisonFiberGame.slot v := by
  rcases v with a | (b | c) <;> rfl

theorem literal_slot_of_valid (r : FinalWord) (h : ValidEncodedRow r) (s : Fin 3) :
    nameSlot (literalNameAt (decode r) s) = s := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  fin_cases s <;> simp [literalNameAt, decode, decodeName, nameSlot, h₀, h₁, h₂]


noncomputable section

def variableSet (rows : List FinalRow) : Finset Name :=
  Finset.univ.biUnion fun i : Fin rows.length =>
    Finset.univ.image fun s : Fin 3 => literalNameAt (rows.get i) s

abbrev Variable (rows : List FinalRow) := ↑(variableSet rows)

theorem mem_variableSet {rows : List FinalRow} {v : Name} :
    v ∈ variableSet rows ↔ ∃ (i : Fin rows.length) (s : Fin 3), literalNameAt (rows.get i) s = v := by
  simp [variableSet]

def send (rows : List FinalRow) (x : Fin 3 × Fin rows.length) : Variable rows :=
  ⟨literalNameAt (rows.get x.2) x.1, mem_variableSet.mpr ⟨x.2,x.1,rfl⟩⟩

instance variableNonempty (rows : List FinalRow) [Nonempty (Fin rows.length)] :
    Nonempty (Variable rows) := ⟨send rows (0,Classical.choice inferInstance)⟩

def listMass (rows : List FinalRow) : ℝ :=
  (Fintype.card (Fin 3 × Fin rows.length) : ℝ)⁻¹

theorem listMass_total (rows : List FinalRow) [Nonempty (Fin rows.length)] :
    ∑ _x : Fin 3 × Fin rows.length, listMass rows = 1 := by
  have h : (Fintype.card (Fin 3 × Fin rows.length) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,listMass,mul_inv_cancel₀ h]

def game (rows : List FinalRow) [Nonempty (Fin rows.length)] :
    Game (Fin rows.length) (Variable rows) Answer Bool :=
  SampledComparisonGame.game (fun _ => listMass rows) (fun _ => by unfold listMass; positivity)
    (listMass_total rows) Prod.snd (send rows) (fun i => (rows.get i).rhs)
    (fun _ v => nameSlot v.val)

theorem emit_nonempty (rows : Array BaseRow) [Nonempty (Fin rows.size)] (k : ℕ) :
    Nonempty (Fin (emit rows k).length) := by
  have h : 0 < rows.size := by
    simpa using (Fintype.card_pos : 0 < Fintype.card (Fin rows.size))
  have h' : 0 < (emit rows k).length := by
    rw [emit_length]
    exact pow_pos (Nat.mul_pos (by decide) h) _
  exact ⟨⟨0,h'⟩⟩

section Transport
variable (rows : Array BaseRow) (B k : ℕ) (hf : Fits rows B) (hs : Sorted rows)
variable [Nonempty (Fin rows.size)]

local notation "out" => emit rows k
local notation "K" => TypedKey rows.size B k
local instance : Nonempty (Fin (out).length) := emit_nonempty rows k

private def listKey (a : Fin 3 × Fin (out).length) : K :=
  name (typedL rows B hf hs k) (publicRow rows B hf hs k a.2) a.1

local notation "key" => listKey rows B k hf hs

private theorem key_wire (a : Fin 3 × Fin (out).length) :
    variableCode (key a) = (send out a).val :=
  list_visible_name rows B hf hs k a.2 a.1


include hf hs in
private theorem exists_key (v : Variable out) : ∃ t : K, variableCode t = v.val := by
  obtain ⟨i,s,he⟩ := mem_variableSet.mp v.property
  exact ⟨key (s,i),(key_wire rows B k hf hs (s,i)).trans he⟩

private def activeEmbedding : Variable out ↪ K :=
  ⟨fun v => (exists_key rows B k hf hs v).choose, fun a b h => by
    apply Subtype.ext
    exact ((exists_key rows B k hf hs a).choose_spec).symm.trans
      ((congrArg variableCode h).trans (exists_key rows B k hf hs b).choose_spec)⟩

private theorem activeEmbedding_send (a : Fin 3 × Fin (out).length) :
    activeEmbedding rows B k hf hs (send out a) = key a := by
  apply variableCode_injective
  exact (exists_key rows B k hf hs (send out a)).choose_spec.trans
    (key_wire rows B k hf hs a).symm

theorem emitted_value_eq_list :
    entangledValue (emittedGame rows B hf hs k) = entangledValue (game out) := by
  classical
  let e := activeEmbedding rows B k hf hs
  let T := fun a : Fin 3 × Fin (out).length => listMass out
  have hkey : key = e ∘ send out := funext fun a => (activeEmbedding_send rows B k hf hs a).symm
  apply HaltingLCS.SupportedQuestionTransport.value_eq_of_zero_extension
    (emittedGame rows B hf hs k) (game out) (Function.Embedding.refl _) e
  · intro i v
    change SampledComparisonGame.pushedWeight T Prod.snd key i (e v) =
      SampledComparisonGame.pushedWeight T Prod.snd (send out) i v
    rw [hkey]
    simp only [SampledComparisonGame.pushedWeight, Function.comp_apply, e.injective.eq_iff]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : x.2 = i ∧ send out x = v <;> simp only [hh,ite_true,ite_false]
  · intro i v a b
    change decide (_ ∧ responseAtSlot a (ComparisonFiberGame.slot (e v)) = b) =
      decide (_ ∧ responseAtSlot a (nameSlot v.val) = b)
    have hv : variableCode (e v) = v.val := (exists_key rows B k hf hs v).choose_spec
    have hslot : ComparisonFiberGame.slot (e v) = nameSlot v.val :=
      (variableCode_nameSlot (e v)).symm.trans (congrArg nameSlot hv)
    exact congrArg (fun s : Fin 3 => decide
      (parity3 a = ((out).get i).rhs ∧ responseAtSlot a s = b)) hslot
  · intro i v huv
    have hv : v ∉ Set.range e := huv.resolve_left (fun hn => hn ⟨i,rfl⟩)
    change SampledComparisonGame.pushedWeight T Prod.snd key i v = 0
    rw [hkey]
    unfold SampledComparisonGame.pushedWeight
    apply Finset.sum_eq_zero
    intro a _
    have he : e (send out a) ≠ v := fun h => hv ⟨send out a,h⟩
    simp [he]

end Transport

end
end HaltingLCS.NativeFinalListGame

#print axioms HaltingLCS.NativeFinalListGame.emitted_value_eq_list
