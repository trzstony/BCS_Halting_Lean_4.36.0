module

public import VidickSerializedValue
public import VidickTaggedComputability
import Mathlib.Tactic

/-! The recursively enumerable threshold predicate applies to all valid
positive three-variable input tables, not just those produced by HALT. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.VidickWirePromise

open QuantumParallelRepetition
open ThreeVariableVerifierCore (Equation)
open TaggedRawVerifierWeights VidickTaggedData VerifierWireFormat RationalVerifierCode

structure ValidWire (L : List EncodedRow) : Prop where
  positive : ∀ r ∈ L, 0 < (decode r).mass
  distinct : ∀ r ∈ L, Function.Injective (decode r).atSlot
  normalized : ((L.map decode).map WireRow.mass).sum = 1

def V (L : List EncodedRow) := Fin ((data L).nX + 1)

instance (L : List EncodedRow) : Fintype (V L) := inferInstanceAs (Fintype (Fin _))
instance (L : List EncodedRow) : DecidableEq (V L) := inferInstanceAs (DecidableEq (Fin _))
instance (L : List EncodedRow) : Encodable (V L) := inferInstanceAs (Encodable (Fin _))
instance (L : List EncodedRow) : Nonempty (V L) := ⟨(0 : Fin _)⟩

theorem slot_bound (L : List EncodedRow) (j : Fin L.length) (i : Fin 3) :
    (decode L[j.val]).atSlot i < (data L).nX + 1 := by
  have h := (VidickSerializedValue.slot_names_bound L (List.getElem_mem j.isLt) i).2
  unfold varTag at h
  omega

def typedSlot (L : List EncodedRow) (j : Fin L.length) (i : Fin 3) : V L :=
  ⟨(decode L[j.val]).atSlot i, slot_bound L j i⟩

def canonical (L : List EncodedRow) (h : ValidWire L) : Code (Fin L.length) (V L) where
  row j := (typedSlot L j, (decode L[j.val]).rhs)
  mass j := (decode L[j.val]).mass
  nonneg j := (h.positive _ (List.getElem_mem j.isLt)).le
  normalized := by
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map L (fun r => (decode r).mass)]
    change (L.map (WireRow.mass ∘ decode)).sum = 1
    rw [← List.map_map]
    exact h.normalized
  distinct j a b he := h.distinct _ (List.getElem_mem j.isLt) (congrArg Fin.val he)

theorem encode_canonical (L : List EncodedRow) (h : ValidWire L) (j : Fin L.length) :
    encodeRow (canonical L h) j = decode L[j.val] := by
  cases hj : L[j.val] with
  | mk ek mc =>
    rcases ek with ⟨x,y,z,b⟩
    simp only [encodeRow, canonical, typedSlot, decode, hj]
    rfl

theorem serialize_canonical (L : List EncodedRow) (h : ValidWire L) :
    serialize (canonical L h) = L.map decode := by
  have hSort : Encodable.sortedUniv (Fin L.length) = List.finRange L.length :=
    Fin.sort_univ L.length
  rw [serialize, hSort, ← List.ofFn_eq_map]
  exact (congrArg List.ofFn (funext (encode_canonical L h))).trans
    (List.ofFn_getElem_eq_map L decode)

theorem positive_serialize_canonical (L : List EncodedRow) (h : ValidWire L) :
    L.map decode = PositiveVerifierWire.support (serialize (canonical L h)) := by
  rw [serialize_canonical, PositiveVerifierWire.support]
  symm
  apply List.filter_eq_self.mpr
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
  exact decide_eq_true (h.positive r hr)

theorem positive_values (L : List EncodedRow) (h : ValidWire L) (r : EncodedRow) (hr : r ∈ L) :
    r.2.2.1 ≤ r.2.1 := by
  have hp := h.positive r hr
  change 0 < PrimitiveGaussianCodes.ratValue r.2 at hp
  unfold PrimitiveGaussianCodes.ratValue at hp
  have hd : (0 : ℚ) < PrimitiveGaussianCodes.denominator r.2 := by
    unfold PrimitiveGaussianCodes.denominator
    positivity
  have he := (div_pos_iff_of_pos_right hd).mp hp
  exact (by exact_mod_cast sub_pos.mp he : r.2.2.1 < r.2.1).le

theorem value_eq (L : List EncodedRow) (h : ValidWire L) :
    MIPRE.quantumValue (data L).game =
      entangledValue (ThreeVariableVerifierCore.game (sampler (canonical L h))) :=
  VidickSerializedValue.value_eq (canonical L h) L
    (positive_serialize_canonical L h) (positive_values L h)

def accepts (L : List EncodedRow) : Prop := (19 : ℝ) / 20 < MIPRE.quantumValue (data L).game

theorem accepts_re : REPred accepts :=
  semidecides_of_exact_description data VidickTaggedComputability.data_computable _
    (fun _ => rfl)

theorem accepts_perfect (L : List EncodedRow) (h : ValidWire L)
    (S : Strategy (ThreeVariableVerifierCore.game (sampler (canonical L h))))
    (hS : S.winProbability = 1) : accepts L := by
  have hi := le_csSup (winProbabilities_bddAbove (ThreeVariableVerifierCore.game (sampler (canonical L h))))
    (show S.winProbability ∈ Set.range Strategy.winProbability from ⟨S, rfl⟩)
  change S.winProbability ≤ entangledValue (ThreeVariableVerifierCore.game (sampler (canonical L h))) at hi
  unfold accepts
  rw [value_eq L h]
  linarith only [hi, hS]

theorem rejects_no_case (L : List EncodedRow) (h : ValidWire L)
    (hn : entangledValue (ThreeVariableVerifierCore.game (sampler (canonical L h))) ≤ 914 / 1000) :
    ¬ accepts L := by
  unfold accepts
  rw [value_eq L h]
  intro hp
  linarith only [hp, hn]

end Papers.LowTotalDegree.BCSHalting.VidickWirePromise
