import NativeBinarySelectionCorrect
import NativeDetectorFidelity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-! Native relation sampling from actual framed relator coefficient rows.
Elimination chooses the original basis, then the coefficient detector
selects a binary linear combination of those exact originals. -/

namespace HaltingLCS.NativeRelationSamples

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows HaltingLCS.NativeBinarySelection
open HaltingLCS.NativeDetectorFidelity HaltingLCS.DetectingSupport
open scoped BigOperators

def basisRows (p : Input) : List Row := (scan p.1 p.2).2

theorem basisRows_polytime : ComputableInPolyTime basisRows eInput eRows := scan_polytime.snd'

def samples (p : Input) : List Row :=
  let bs := basisRows p
  (rows bs.length).map (fun a => Cslib.BitString.listXorSelected p.1 a bs)

theorem samples_polytime :
    ComputableInPolyTime samples eInput eRows := by
  let eb := encPair eInput encBits
  have ha : ComputableInPolyTime (fun p => rows (basisRows p).length) eInput eRows :=
    rows_polytime.comp ((length_list encBits).comp basisRows_polytime)
  have he := fst eInput encBits
  have hh := bitsXorSelected.comp (((fst encUnary eRows).comp he).prod
    ((snd eInput encBits).prod (basisRows_polytime.comp he)))
  exact mapWithInput ha hh

def relationSamples (p : Input) : ℕ × ℕ × Array WeightedRow :=
  let bs := basisRows p
  (p.1, bs.length, ((samples p).map fun r => (r, 1, (samples p).length)).toArray)

def encRelationSamples : (ℕ × ℕ × Array WeightedRow) ↪ List Bool :=
  encPair encUnary (encPair encUnary (arrayEnc encWeightedRow))

theorem relationSamples_polytime :
    ComputableInPolyTime relationSamples eInput encRelationSamples := by
  have hd := (length_list encBits).comp basisRows_polytime
  have hn := unary_to_binary.comp ((length_list encBits).comp samples_polytime)
  have hw : ComputableInPolyTime (fun p : Input × Row => (p.2, 1, (samples p.1).length))
      (encPair eInput encBits) encWeightedRow :=
    (snd eInput encBits).prod ((const 1).prod (hn.comp (fst eInput encBits)))
  exact (fst encUnary eRows).prod (hd.prod
    ((toArray_polytime encWeightedRow).comp (mapWithInput samples_polytime hw)))

def bitsAt (w : Row) (n : ℕ) : Fin n → Bool := fun i => w.getD i.val false

theorem bitsAt_wire {n : ℕ} (w : Row) (hw : w.length = n) :
    List.ofFn (bitsAt w n) = w := by
  apply List.ext_getElem (by simpa using hw.symm)
  intro i hi hi'
  simp only [bitsAt, List.getElem_ofFn]
  exact List.getD_eq_getElem w false hi'

theorem rowVec_ofFn {n : ℕ} (b : Fin n → Bool) :
    rowVec n (List.ofFn b) = fun i => bitValue (b i) := by
  funext i
  rw [rowVec_getElem (by simp), List.getElem_ofFn]

def bitValueHom : Bool →+ ZMod 2 where
  toFun := bitValue
  map_zero' := rfl
  map_add' a b := bitValue_xor a b

theorem xorSelected_exact {n : ℕ} (bs : List Row) (a : Row)
    (hw : ∀ b ∈ bs, b.length = n) (ha : a.length = bs.length) :
    rowVec n (Cslib.BitString.listXorSelected n a bs) =
      ∑ i : Fin bs.length, bitValue (bitsAt a bs.length i) • rowVec n (bs.get i) := by
  let f : Fin bs.length → Cslib.BitString n := fun i => bitsAt (bs.get i) n
  have hf : List.ofFn (fun i => List.ofFn (f i)) = bs := by
    conv_rhs => rw [← List.ofFn_get bs]
    apply congrArg List.ofFn
    funext i
    exact bitsAt_wire _ (hw _ (List.get_mem _ _))
  have h := Cslib.BitString.listXorSelected_eq_ofFn_sum (bitsAt a bs.length) f
  rw [bitsAt_wire _ ha, hf] at h
  rw [h, rowVec_ofFn]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowVec]
  change bitValue (∑ i, (if bitsAt a bs.length i then f i else 0) j) = _
  change bitValueHom (∑ i, (if bitsAt a bs.length i then f i else 0) j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases hbit : bitsAt a bs.length i <;>
    simp only [hbit, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true, Pi.zero_apply,
      bitValue_true, bitValue_false, zero_mul, one_mul, f, bitsAt, bitValueHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Bool.zero_eq_false]

theorem samples_count (p : Input) : (samples p).length = (rows (basisRows p).length).length := by
  simp [samples]

theorem samples_exact (p : Input) (a : Row) (ha : a ∈ rows (basisRows p).length) :
    rowVec p.1 (Cslib.BitString.listXorSelected p.1 a (basisRows p)) =
      ∑ i : Fin (basisRows p).length, bitValue (bitsAt a (basisRows p).length i) •
        rowVec p.1 ((basisRows p).get i) := by
  have hh : ∀ r ∈ basisRows p, r.length = p.1 := (scan_bounded p.1 p.2).2.2.2
  have hwidth : a.length = (basisRows p).length := by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
    exact row_length _ z
  exact xorSelected_exact _ _ hh hwidth

theorem basisRows_span (p : Input) (hw : ∀ r ∈ p.2, r.length = p.1) :
    Submodule.span F₂ (Set.range (rowFamily p.1 (basisRows p))) = rowSpace p.1 p.2 :=
  (rowSpace_eq_span_range p.1 (basisRows p)).symm.trans (scan_correct p.2 hw).retained_span

noncomputable def selectedBasis (p : Input) (hw : ∀ r ∈ p.2, r.length = p.1) :
    Module.Basis (Fin (basisRows p).length) F₂ (rowSpace p.1 p.2) :=
  (Module.Basis.span (scan_correct p.2 hw).independent).map
    (LinearEquiv.ofEq _ _ (basisRows_span p hw))

theorem selectedBasis_apply (p : Input) (hw : ∀ r ∈ p.2, r.length = p.1)
    (i : Fin (basisRows p).length) :
    ((selectedBasis p hw i : rowSpace p.1 p.2) : V p.1) = rowVec p.1 ((basisRows p).get i) := by
  simp only [selectedBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply, rowFamily, basisRows]

theorem sample_interpret (p : Input) (hw : ∀ r ∈ p.2, r.length = p.1)
    (a : Row) (ha : a ∈ rows (basisRows p).length) :
    rowVec p.1 (Cslib.BitString.listXorSelected p.1 a (basisRows p)) =
      ((interpret (selectedBasis p hw) a : rowSpace p.1 p.2) : V p.1) := by
  rw [samples_exact p a ha]
  change _ = (rowSpace p.1 p.2).subtype (interpret (selectedBasis p hw) a)
  rw [interpret, Module.Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change _ = bitZ (a.getD i.val false) •
    ((selectedBasis p hw i : rowSpace p.1 p.2) : V p.1)
  rw [selectedBasis_apply]
  rfl

theorem samples_canonical (p : Input) (hw : ∀ r ∈ p.2, r.length = p.1)
    (hd : 0 < (basisRows p).length) :
    ((samples p).map (rowVec p.1)).Perm
      (List.ofFn fun i =>
        ((basisSample (selectedBasis p hw) (fieldSeedAt (basisRows p).length i) :
          rowSpace p.1 p.2) : V p.1)) := by
  have h := (sample_permutation hd (selectedBasis p hw)).map
    (fun r : rowSpace p.1 p.2 => (r : V p.1))
  simp only [List.map_map, List.map_ofFn, Function.comp_def] at h
  rw [samples, List.map_map]
  convert h using 1
  apply List.map_congr_left
  intro a ha
  exact sample_interpret p hw a ha

theorem samples_rank_zero (p : Input) (h : (basisRows p).length = 0) :
    samples p = [List.replicate p.1 false] := by
  have hnil := List.length_eq_zero_iff.mp h
  simp [samples, h, hnil, rows_zero, Cslib.BitString.listXorSelected]

end HaltingLCS.NativeRelationSamples

#print axioms HaltingLCS.NativeRelationSamples.relationSamples_polytime
#print axioms HaltingLCS.NativeRelationSamples.samples_exact

#print axioms HaltingLCS.NativeRelationSamples.samples_canonical
#print axioms HaltingLCS.NativeRelationSamples.samples_rank_zero
