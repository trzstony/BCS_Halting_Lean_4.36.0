import NativeConcreteKernel
import Papers.LowTotalDegree.BCSHalting.CanonicalVerifierLines

/-! Explicit global bit names and numerical local slot coordinates for
the residue-field kernel verifier. These are arithmetic names, not a
chosen finite-set enumeration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeConcreteViewLabels

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY HaltingLCSKernelSampler Tuple
open HaltingLCS.NativeConcreteKernel
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCS.NativeCoefficientRows

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def toCardFin {A : Type} [Fintype A] {r : ℕ} (e : A ≃ Fin r) : A ≃ Fin (Fintype.card A) :=
  e.trans (finCongr ((Fintype.card_congr e).trans (Fintype.card_fin r)).symm)

def rawNameEquiv (n d : ℕ) :
    Name (K M) (K M) n d ≃ Fin (n + ((2^k)^d * 2^k)) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr (CanonicalVerifierLines.pointLabel (label M)) (label M)).trans
      finProdFinEquiv)).trans finSumFinEquiv

def nameEquiv (n d : ℕ) :
    Name (K M) (K M) n d ≃ Fin (Fintype.card (Name (K M) (K M) n d)) :=
  toCardFin (rawNameEquiv M n d)

theorem input_name (n d : ℕ) (i : Fin n) : (nameEquiv M n d (.inl i)).val = i.val := rfl

theorem proof_name (n d : ℕ) (z : Pt (K M) d) (b : K M) :
    (nameEquiv M n d (.inr (z,b))).val =
      n + ((label M b).val + 2^k * (CanonicalVerifierLines.pointLabel (label M) z).val) := rfl

theorem firstLabels_val {s : ℕ} (hs : s ≤ Fintype.card (K M)) (i : Fin s) :
    (label M (firstLabels M hs i)).val = i.val := by
  change ((label M) ((label M).symm (Fin.castLE (hs.trans_eq (nativeField_card M)) i))).val = i.val
  rw [Equiv.apply_symm_apply]
  rfl

theorem mem_outside_first {s : ℕ} (hs : s ≤ Fintype.card (K M)) (x : K M) :
    x ∈ ProjectionPCPCurves.outside (firstLabels M hs) ↔ s ≤ (label M x).val := by
  rw [ProjectionPCPCurves.mem_outside]
  constructor
  · intro h
    by_contra! hx
    let j : Fin s := ⟨(label M x).val, hx⟩
    apply h j
    apply (label M).injective
    apply Fin.ext
    exact (firstLabels_val M hs j).symm
  · intro h i hi
    have he : (label M x).val = i.val :=
      (congrArg (fun y => (label M y).val) hi).trans (firstLabels_val M hs i)
    omega

/-- The punctured coordinates are exactly the residue labels from `s`
to the end. The inverse adds the public offset rather than searching. -/
def outsideCode {s : ℕ} (hs : s ≤ Fintype.card (K M)) :
    {x // x ∈ ProjectionPCPCurves.outside (firstLabels M hs)} ≃ Fin (2^k-s) where
  toFun x := ⟨(label M x.val).val - s, by
    have hx := (label M x.val).isLt
    have hge := (mem_outside_first M hs x.val).mp x.property
    omega⟩
  invFun i := by
    let j : Fin (2^k) := ⟨s+i.val, by have hi := i.isLt; omega⟩
    refine ⟨(label M).symm j, (mem_outside_first M hs _).mpr ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Nat.le_add_right _ _
  left_inv x := by
    apply Subtype.ext
    apply (label M).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    have hge := (mem_outside_first M hs x.val).mp x.property
    change s + ((label M x.val).val - s) = (label M x.val).val
    omega
  right_inv i := by
    apply Fin.ext
    change (label M ((label M).symm ⟨s+i.val,_⟩)).val - s = i.val
    rw [Equiv.apply_symm_apply]
    exact Nat.add_sub_cancel_left _ _

theorem outsideCode_val {s : ℕ} (hs : s ≤ Fintype.card (K M))
    (x : {x // x ∈ ProjectionPCPCurves.outside (firstLabels M hs)}) :
    (outsideCode M hs x).val = (label M x.val).val - s := rfl

def canonicalLinePoint {d : ℕ} (l : Line (K M) d) : K M ≃ l.val :=
  Equiv.ofBijective
    (fun t => ⟨CanonicalVerifierLines.point (label M) l t, by
      rw [← CanonicalVerifierLines.line_eq (label M) l]
      exact EndToEnd.mem_line.mpr ⟨t, rfl⟩⟩) (by
    constructor
    · intro a b h
      exact CanonicalVerifierLines.point_injective (label M) l (congrArg Subtype.val h)
    · intro y
      have hy : y.val ∈ EndToEnd.line (CanonicalVerifierLines.base (label M) l)
          (CanonicalVerifierLines.step (label M) l) := by
        simpa only [CanonicalVerifierLines.line_eq] using y.property
      obtain ⟨t, h⟩ := EndToEnd.mem_line.mp hy
      exact ⟨t, Subtype.ext h⟩)

theorem canonicalLinePoint_value {d : ℕ} (l : Line (K M) d) (t : K M) :
    (canonicalLinePoint M l t).val = CanonicalVerifierLines.point (label M) l t := rfl

def lineSlots {d : ℕ} (l : Line (K M) d) : l.val × K M ≃ Fin (2^k * 2^k) :=
  ((Equiv.prodCongr (canonicalLinePoint M l).symm (Equiv.refl _)).trans
    (Equiv.prodCongr (label M) (label M))).trans finProdFinEquiv

def puncturedSlots {s : ℕ} (hs : s ≤ Fintype.card (K M)) :
    HaltingLCSKernelCurveCorrection.Slot (B := K M) (firstLabels M hs) ≃ Fin ((2^k-s) * 2^k) :=
  (Equiv.prodCongr (outsideCode M hs) (label M)).trans finProdFinEquiv

end

end HaltingLCS.NativeConcreteViewLabels

#print axioms HaltingLCS.NativeConcreteViewLabels.proof_name
#print axioms HaltingLCS.NativeConcreteViewLabels.outsideCode
#print axioms HaltingLCS.NativeConcreteViewLabels.canonicalLinePoint_value
