import NativeKernelEmittedBranchOrdinary
import NativeKernelEmittedBranchPartial
import NativeKernelEmittedBranchLink
import NativeOrderedViewFidelity
import NativeConcreteViewLaw

/-! The executable local answers and ordered indices instantiate the
canonical robust verifier. The casts below only reconcile widths of
finite lists with cardinalities; they do not permute slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
namespace HaltingLCS.NativeKernelCanonicalEmission

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open HaltingLCSKernelSampler HaltingLCSKernelCurveCorrection HaltingLCSCodeView
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeConcreteViewLabels HaltingLCS.NativeConcreteViewLaw
open HaltingLCS.NativeKernelBranchImagesCore
open HaltingLCS.NativeKernelEmittedBranchFidelity
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeBinarySelection (rowSpace)
open HaltingLCS.NativeLegalViewPackets (CoefficientView computeView)
open HaltingLCS.NativeOrderedViewFidelity (Witness)
open ProjectionPCPFieldBitNativeCodec

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List Row)
local notation "k" => fieldWidth (kernelTarget n)
local notation "m" => Chosen.gridDimension n
local notation "h" => Chosen.gridSide n
local notation "d" => ((m+m)+1)
local notation "M" => S.modulus
local notation "F" => K M
local notation "hk" => fieldWidth_pos (kernelTarget n)
local notation "D" => NativeConcreteKernel.data M n mat hk (exact_room S)
local notation "R" => Query F (Pt F (m+m)) d n
local notation "P" => partialNodeCount h m

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = k) := ⟨S.degree⟩

abbrev V := canonicalViews M n mat hk (exact_room S)
abbrev QSlots (q : R) := Slots (B := F) (D).nodes (D).linkNode q

def readSlot (q : R) (t : QSlots S mat q) : ℕ :=
  (nameEquiv M n d (slotIndex (D).nodes (D).pointList (D).linkNode (D).inputLocation q t)).val

def legalSlot (q : R) : Submodule Bit (QSlots S mat q → Bit) :=
  legal (D).nodes (D).checkSpace (D).linkNode (honestDegree h m) (D).encode (D).lambda lineCoord q

theorem canonical_legal (q : R) :
    (V S mat).legal q =
      orderedSpace (slotCodes M n mat hk (exact_room S) q) (legalSlot S mat q) := by
  ext y
  let e₀ : QSlots S mat q ≃ Fin ((V S mat).width q) := Fintype.equivFin _
  let e₁ := slotCodes M n mat hk (exact_room S) q
  change (fun s : QSlots S mat q => y ((e₁.symm.trans e₀).symm (e₀ s))) ∈ legalSlot S mat q ↔
    (y ∘ e₁) ∈ legalSlot S mat q
  have hfun : (fun s => y ((e₁.symm.trans e₀).symm (e₀ s))) = y ∘ e₁ := by
    funext s
    change y (e₁ (e₀.symm (e₀ s))) = y (e₁ s)
    exact congrArg (fun a => y (e₁ a)) (e₀.symm_apply_apply s)
  rw [hfun]

private theorem width_space {T : Type} {a b : ℕ}
    (e : T ≃ Fin a) (hAB : a = b) (C : Submodule Bit (T → Bit)) (rows : List Row)
    (H : rowSpace b rows = orderedSpace (e.trans (finCongr hAB)) C) :
    rowSpace a rows = orderedSpace e C := by
  subst b
  simpa only [finCongr_refl,Equiv.trans_refl] using H

private theorem indexed_get {A : Type} {w : ℕ} {xs : List A} {f : Fin w → A}
    (hx : xs = List.ofFn f) (e : xs.length = w) (j : Fin xs.length) :
    xs.get j = f (Fin.cast e j) := by
  subst xs
  rw [List.get_eq_getElem,List.getElem_ofFn]
  rfl

private theorem witness_of {q : R} {v : CoefficientView} {s : ℕ}
    (e : QSlots S mat q ≃ Fin s)
    (he : slotCodes M n mat hk (exact_room S) q = toCardFin e)
    (hn : v.2.2.1 = List.ofFn (readSlot S mat q ∘ e.symm))
    (hl : rowSpace s (computeView v).2.2.2.1 = orderedSpace e (legalSlot S mat q)) :
    Witness (V S mat) q v := by
  let hv : v.2.2.1.length = s := (congrArg List.length hn).trans List.length_ofFn
  let hh : s = (V S mat).width q :=
    ((Fintype.card_congr e).trans (Fintype.card_fin s)).symm
  refine ⟨hv.trans hh,?_,?_⟩
  · intro j
    rw [indexed_get hn hv j]
    change _ = ((canonicalViews M n mat hk (exact_room S)).index q (Fin.cast (hv.trans hh) j)).val
    have hi := congrArg Fin.val (canonicalIndex M n mat hk (exact_room S) q (Fin.cast (hv.trans hh) j))
    refine Eq.trans ?_ hi.symm
    change readSlot S mat q (e.symm (Fin.cast hv j)) =
      readSlot S mat q ((slotCodes M n mat hk (exact_room S) q).symm (Fin.cast (hv.trans hh) j))
    rw [he]
    change readSlot S mat q (e.symm (Fin.cast hv j)) =
      readSlot S mat q (e.symm (Fin.cast hh.symm (Fin.cast (hv.trans hh) j)))
    rw [Fin.cast_cast]
  · have h0 : rowSpace v.2.2.1.length (computeView v).2.2.2.1 =
        orderedSpace (e.trans (finCongr hv.symm)) (legalSlot S mat q) := by
      exact width_space (e.trans (finCongr hv.symm)) hv (legalSlot S mat q)
        (computeView v).2.2.2.1 (by
          have hEq : (e.trans (finCongr hv.symm)).trans (finCongr hv) = e := by
            ext t
            rfl
          rw [hEq]
          exact hl)
    rw [h0,canonical_legal S mat q,he]
    ext u
    rw [orderedSpace_mem]
    change (fun t => u (Fin.cast hv.symm (e t))) ∈ legalSlot S mat q ↔
      (fun t => u (Fin.cast (hv.trans hh).symm (Fin.cast hh (e t)))) ∈ legalSlot S mat q
    simp only [Fin.cast_cast]

theorem ordinary_witness (budget key : ℕ) (mass : Fraction)
    (l : LocalVerifierSampler.Line F d) :
    Witness (V S mat) (.inl l) (emitted S mat budget key mass (.inl l)) := by
  refine witness_of S mat (q := (.inl l : R)) (v := emitted S mat budget key mass (.inl l))
    (lineSlots M l) ?_ ?_ ?_
  · rfl
  · exact ordinary_names S mat budget key mass l
  · apply width_space (lineSlots M l) (NativeKernelBranchImages.ordinarySize S l).symm
    exact ordinary_legal S mat budget key mass l

theorem partial_witness (budget key : ℕ) (mass : Fraction) (z : Pt F (m+m)) (w : Pt F d) :
    Witness (V S mat) (.inr (.inl (z,w))) (emitted S mat budget key mass (.inr (.inl (z,w)))) := by
  refine witness_of S mat (q := (.inr (.inl (z,w)) : R))
    (v := emitted S mat budget key mass (.inr (.inl (z,w))))
    (NativeKernelBranchImages.partialSlots S mat) ?_ ?_ ?_
  · rfl
  · exact partial_names_all S mat budget key mass z w
  · apply width_space (NativeKernelBranchImages.partialSlots S mat)
      (NativeKernelBranchImages.partialSlotCount S mat).symm
    exact partial_legal S mat budget key mass z w

local notation "h₁" => NativeKernelBranchImages.HasOne S
local notation "C₁" => ((2^k-1)*2^k)
local notation "nodes₁" => firstLabels M h₁

private def linkHalf (t : Fin 1 → F) (ht : t = nodes₁) :
    Slot (B := F) t ≃ Fin C₁ := by
  rw [ht]
  exact puncturedSlots M h₁

private def linkBoth (t : Fin 1 → F) (ht : t = nodes₁) :
    (Slot (B := F) t ⊕ Slot (B := F) t) ≃ Fin (C₁+C₁) :=
  (Equiv.sumCongr (linkHalf S t ht) (linkHalf S t ht)).trans finSumFinEquiv

private def linkName (t : Fin 1 → F) (i : Fin n) (w : Pt F d) (loc : Pt F d) :
    (Slot (B := F) t ⊕ Slot (B := F) t) → ℕ
  | .inl u => (nameEquiv M n d
      (.inr (ProjectionPCPCurves.point t (fun _ => loc) w u.1.val,u.2))).val
  | .inr _ => (nameEquiv M n d (.inl i)).val

private theorem link_name_list (t : Fin 1 → F) (ht : t = nodes₁)
    (i : Fin n) (w : Pt F d) (loc : Pt F d) :
    List.ofFn (linkName S t i w loc ∘ (linkBoth S t ht).symm) =
      List.ofFn (linkName S nodes₁ i w loc ∘
        (NativeKernelBranchRows.linkSlots M h₁).symm) := by
  subst t
  rfl

private theorem link_first_zero : nodes₁ 0 = 0 := by
  rw [← NativeKernelBranchImages.linkNode_firstLabels S ([] : List Row)]
  rfl

private theorem link_space {s : ℕ} (e : Fin (C₁+C₁) ≃ Fin s)
    (t : Fin 1 → F) (ht : t = nodes₁) :
    orderedSpace ((linkBoth S t ht).trans e)
      (legalLink t (D).encode (D).lambda (t 0) (honestDegree h m)) =
      orderedSpace ((NativeKernelBranchRows.linkSlots M h₁).trans e)
        (legalLink nodes₁ (D).encode (D).lambda 0 (honestDegree h m)) := by
  subst t
  rw [link_first_zero S]
  rfl

private theorem readSlot_link (i : Fin n) (w : Pt F d)
    (z : Slot (B := F) (D).linkNode ⊕ Slot (B := F) (D).linkNode) :
    readSlot S mat (.inr (.inr (i,w))) z =
      linkName S (D).linkNode i w ((D).inputLocation i) z := by
  cases z <;> rfl

theorem link_witness (budget key : ℕ) (mass : Fraction) (i : Fin n) (w : Pt F d) :
    Witness (V S mat) (.inr (.inr (i,w))) (emitted S mat budget key mass (.inr (.inr (i,w)))) := by
  let ht : (D).linkNode = nodes₁ := NativeKernelBranchImages.linkNode_firstLabels S mat
  refine witness_of S mat (q := (.inr (.inr (i,w)) : R))
    (v := emitted S mat budget key mass (.inr (.inr (i,w))))
    (linkBoth S (D).linkNode ht) ?_ ?_ ?_
  · rfl
  · have heq : readSlot S mat (.inr (.inr (i,w))) ∘ (linkBoth S (D).linkNode ht).symm =
        linkName S (D).linkNode i w ((D).inputLocation i) ∘ (linkBoth S (D).linkNode ht).symm :=
      funext (fun a => readSlot_link S mat i w ((linkBoth S (D).linkNode ht).symm a))
    refine Eq.trans ?_ (congrArg List.ofFn heq).symm
    rw [link_name_list S]
    refine (link_names S mat budget key mass i w).trans ?_
    apply congrArg List.ofFn
    funext a
    simp only [Function.comp_apply]
    cases he : (NativeKernelBranchRows.linkSlots M h₁).symm a <;> rfl
  · apply width_space (linkBoth S (D).linkNode ht) (NativeKernelBranchImages.linkSize S).symm
    change _ = orderedSpace _ (legalLink (D).linkNode (D).encode (D).lambda ((D).linkNode 0) (honestDegree h m))
    exact (link_legal S mat budget key mass i w).trans
      (link_space S mat (finCongr (NativeKernelBranchImages.linkSize S).symm) (D).linkNode ht).symm

theorem witness (budget key : ℕ) (mass : Fraction) (q : R) :
    Witness (V S mat) q (emitted S mat budget key mass q) := by
  rcases q with l | ⟨z,w⟩ | ⟨i,w⟩
  · exact ordinary_witness S mat budget key mass l
  · exact partial_witness S mat budget key mass z w
  · exact link_witness S mat budget key mass i w

end
end HaltingLCS.NativeKernelCanonicalEmission

#print axioms HaltingLCS.NativeKernelCanonicalEmission.ordinary_witness
#print axioms HaltingLCS.NativeKernelCanonicalEmission.partial_witness

#print axioms HaltingLCS.NativeKernelCanonicalEmission.witness
