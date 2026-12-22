import NativeWeightedConversionInput
import NativeCompactDigitization
import NativeCorollaryBaseSerializer
import NativePackedActiveSoundness

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace HaltingLCS.NativeWeightedConversion

open Turing.MultiTapeTM ComputableInPolyTime
open NativeFinitePresentationAlphabet (Alphabet)
open NativeLocalTemplates NativeRowSyntax NativeOrderedEmitter NativeRowEmitter NativePackedActive
open LocalWeighted
open Papers.LowTotalDegree.BCSHalting
open ExplicitCompiler (BaseRow)
open SortedBaseRows (sortAll)
open NativeCodeWeightedJoin (renameWord)

noncomputable section

def gadgetBudget (L : ℕ) : ℕ := max (2 * L) 7

abbrev numericInput (z : Input) := digitize encNat z

theorem gadgetLengths {L : ℕ} {z : Input} (h : Valid L z) :
    (∀ r ∈ (numericInput z).1, 2 * r.1.length ≤ gadgetBudget L) ∧
    4 * (numericInput z).2.length + 3 ≤ gadgetBudget L ∧
    (∀ r ∈ (numericInput z).1, ValidMass r.2) := by
  have hLen (r : NativeCodeWeightedJoin.WeightedRow ℕ) (hr : r ∈ (numericInput z).1) :
      ∃ s ∈ z.1, r = (digitizeWord encNat s.1,s.2) := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact ⟨s,hs,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := hLen r hr
    simpa only [digitizeWord, List.length_map, gadgetBudget] using
      (Nat.mul_le_mul_left 2 (h.2.1 s hs).1).trans (le_max_left (2 * L) 7)
  · obtain ⟨a,ha⟩ := h.1
    simp [numericInput, digitize, digitizeWord, ha, gadgetBudget]
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := hLen r hr
    exact (h.2.1 s hs).2.1

theorem source_pos {L : ℕ} {z : Input} (h : Valid L z) (i : Fin z.1.length) :
    0 < weight z i := (h.2.1 _ (List.get_mem _ _)).2.2

abbrev source (z : Input) := uniformLayout (rel z) (marker z) (weight z)

abbrev bound (L : ℕ) (z : Input) :=
  (usedNames (compileSigned (gadgetBudget L) (numericInput z))).length

def run (L : ℕ) (z : Input) : Table :=
  sortTable (compileCompactBase (gadgetBudget L) (numericInput z))

theorem run_polytime (L : ℕ) :
    ComputableInPolyTime (run L) (encSourceInput encNat) (encList rowEncoding) :=
  sortTable_polytime.comp ((compileCompactBase_polytime (gadgetBudget L)).comp
    (digitize_polytime encNat))

def fidelity {L : ℕ} {z : Input} (h : Valid L z) :
    ActiveFidelity (source z) (baseArray (run L z)) (bound L z) := by
  let x := numericInput z
  let K := gadgetBudget L
  have hg := gadgetLengths h
  let wire : Alphabet z ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let e : Fin z.1.length ≃ Fin z.1.length := Equiv.refl _
  have hRel (i : Fin z.1.length) : (rel z i).map (LocalWeighted.Rename.signedName wire) =
      (z.1.get (e i)).1 := rel_restore z i
  have hW : (marker z).map (LocalWeighted.Rename.signedName wire) = z.2 :=
    NativeFinitePresentationAlphabet.liftMarker_restore z
  have hw (i : Fin z.1.length) : weight z i = ratMass (z.1.get (e i)).2 := rfl
  let F := nativeEncodedCompactWeightedFidelity wire encNat z (rel z) (marker z) (weight z)
    e hRel hW hw K hg.1 hg.2.1 hg.2.2 (source_pos h)
  have he : baseArray (run L z) =
      sortAll (literalCopyArray (originalWeightedRows (compactRows (compileSigned K x)))) := by
    rw [run, baseArray_sortTable, compileCompactBase_exact _ _ hg.1 hg.2.1 hg.2.2]
    rfl
  exact he.symm ▸ F.copiedActive

end
end HaltingLCS.NativeWeightedConversion

#print axioms HaltingLCS.NativeWeightedConversion.run_polytime
#print axioms HaltingLCS.NativeWeightedConversion.fidelity
