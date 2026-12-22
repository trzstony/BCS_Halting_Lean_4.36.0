import NativeConcreteViewLabels
import NativeCanonicalViewTransport

/-! The literal local slot order and global arithmetic labels instantiate
the actual residue-field verifier. Its exact weighted kernel law and
robustness are transported from the checked semantic verifier. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeConcreteViewLaw

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY HaltingLCSKernelSampler HaltingLCSCodeView Tuple
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteViewLabels
open HaltingLCS.NativeCanonicalViewTransport
open HaltingLCS.NativeCoefficientRows HaltingLCS.NativeBinaryNullspace
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open Turing.MultiTapeTM

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

private theorem foldr_false (e : ℕ) : (List.replicate e false).foldr Nat.bit 0 = 0 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [List.replicate_succ, List.foldr_cons, ih]; rfl

theorem zero_label : (label M 0).val = 0 := by
  change (fieldLabel M (Fact.out) (Fact.out) 0).val = 0
  rw [← fieldLabel_exact]
  change (List.ofFn (fun i => nativeFieldBit ((residueEncode M (Fact.out) (Fact.out) 0).get i))).foldr Nat.bit 0 = 0
  simp only [residueEncode_get, map_zero, Pi.zero_apply, nativeFieldBit, zero_ne_one, decide_false,
    List.ofFn_const, foldr_false]

variable (n : ℕ) (mat : List Row) (hk : 0 < k)
  (hroom : fieldThreshold (Chosen.gridSide n) (Chosen.gridDimension n) ≤ Fintype.card (K M))

local notation "D" => data M n mat hk hroom
local notation "s" => Chosen.gridSide n
local notation "m" => Chosen.gridDimension n
local notation "d" => ((m+m)+1)
local notation "R" => Query (K M) (Pt (K M) (m+m)) d n
local notation "S" => ConcreteData.viewData D

/-- For the two punctured branches, order by the residue parameter then
the Hadamard mask. For the link branch the input half is second, with
every repeated input occurrence retained. -/
def slotCodes (q : R) :
    Slots (B := K M) (D).nodes (D).linkNode q ≃ Fin ((S).views.width q) := by
  rcases q with l | ⟨_j,_w⟩ | ⟨_a,_w⟩
  · exact toCardFin (lineSlots M l)
  · exact toCardFin (puncturedSlots M (Nat.le_of_lt (D).punctured))
  · have h1 : 1 ≤ Fintype.card (K M) := Fintype.card_pos
    have hl : (D).linkNode = (firstLabels M h1 : Fin 1 → K M) := by
      funext t
      apply (label M).injective
      apply Fin.ext
      change (label M 0).val = (label M (firstLabels M h1 t)).val
      rw [zero_label, firstLabels_val]
      exact congrArg Fin.val (Subsingleton.elim (0 : Fin 1) t)
    let e : HaltingLCSKernelCurveCorrection.Slot (B := K M) (D).linkNode ≃ Fin ((2^k-1)*2^k) := by
      rw [hl]
      exact puncturedSlots M h1
    exact toCardFin ((Equiv.sumCongr e e).trans finSumFinEquiv)

def globalPerm : Fin (Fintype.card (Name (K M) (K M) n d)) ≃
    Fin (Fintype.card (Name (K M) (K M) n d)) :=
  (Fintype.equivFin _).symm.trans (nameEquiv M n d)

def localPerm (q : R) : Fin ((S).views.width q) ≃ Fin ((S).views.width q) :=
  (slotCodes M n mat hk hroom q).symm.trans (Fintype.equivFin _)

def canonicalViews : Views (Fintype.card (Name (K M) (K M) n d)) R :=
  relabel (S).views (globalPerm M n) (localPerm M n mat hk hroom)

theorem canonicalInput :
    globalPerm M n ∘ (S).inputNames = (fun a : Fin n => nameEquiv M n d (.inl a)) := by
  funext a
  change nameEquiv M n d ((Fintype.equivFin _).symm ((Fintype.equivFin _) (.inl a))) = _
  rw [Equiv.symm_apply_apply]

theorem canonicalIndex (q : R) (z : Fin ((S).views.width q)) :
    (canonicalViews M n mat hk hroom).index q z =
      nameEquiv M n d (slotIndex (S).nodes (S).points (S).linkNode (S).location q
        ((slotCodes M n mat hk hroom q).symm z)) := by
  change nameEquiv M n d ((Fintype.equivFin _).symm ((Fintype.equivFin _)
    (slotIndex (S).nodes (S).points (S).linkNode (S).location q
      ((Fintype.equivFin _).symm ((Fintype.equivFin _) ((slotCodes M n mat hk hroom q).symm z)))))) = _
  simp only [Equiv.symm_apply_apply]
  exact congrArg (fun t : Slots (B := K M) (S).nodes (S).linkNode q =>
    nameEquiv M n d (slotIndex (S).nodes (S).points (S).linkNode (S).location q t))
      ((Fintype.equivFin _).symm_apply_apply ((slotCodes M n mat hk hroom q).symm z))

theorem actualRobust (hmat : mat.length ≤ n) (μ : PMF (Fin n)) :
    Robust (canonicalViews M n mat hk hroom) (law (show 1 ≤ d by omega) μ) (equations n mat) μ
      (fun a => nameEquiv M n d (.inl a)) concreteConstant := by
  rw [← canonicalInput M n mat hk hroom]
  exact robust_relabel (S).views (globalPerm M n) (localPerm M n mat hk hroom) _
    (equations n mat) μ (S).inputNames concreteConstant
    (data_concrete_correct M n mat hmat hk hroom μ).1

theorem actualHonest (hmat : mat.length ≤ n) (μ : PMF (Fin n))
    (x : Word n) (hx : x ∈ equations n mat) (q : R) :
    restrict (canonicalViews M n mat hk hroom) q ((D).honestTable x ∘ (globalPerm M n).symm) ∈
      (canonicalViews M n mat hk hroom).legal q :=
  (relabel_honest (S).views (globalPerm M n) (localPerm M n mat hk hroom) q ((D).honestTable x)).mpr
    ((data_concrete_correct M n mat hmat hk hroom μ).2 x hx q)

theorem actualMixedMean (μ : PMF (Fin n))
    (f : Fin (Fintype.card (Name (K M) (K M) n d)) → ℝ) :
    bitRealExpect (mixedLaw (canonicalViews M n mat hk hroom) (law (show 1 ≤ d by omega) μ)
      (fun a => nameEquiv M n d (.inl a)) μ) f =
      bitRealExpect (mixedLaw (S).views (law (show 1 ≤ d by omega) μ) (S).inputNames μ) (f ∘ globalPerm M n) := by
  rw [← canonicalInput M n mat hk hroom]
  exact mixedMean_relabel (S).views (globalPerm M n) (localPerm M n mat hk hroom) _
    (S).inputNames μ f

end

end HaltingLCS.NativeConcreteViewLaw

#print axioms HaltingLCS.NativeConcreteViewLaw.canonicalIndex
#print axioms HaltingLCS.NativeConcreteViewLaw.actualRobust
#print axioms HaltingLCS.NativeConcreteViewLaw.actualHonest
#print axioms HaltingLCS.NativeConcreteViewLaw.actualMixedMean
