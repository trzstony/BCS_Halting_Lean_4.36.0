import NativeActualPairedInputs
import NativeStableRootCodeTransport

/-! The physical code labels and registry labels are the same bit rows,
in the same order. Only the proofs attached to their indices differ. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
namespace HaltingLCS.NativeActualPairedCoordinates

open Papers.LowTotalDegree.BCSHalting
open NativeActualRootPackets (RawInput register register_spec tiles)
open NativeBasisParametricJoint NativeHaltingLCSSpecification NativeActualPairedInputs
open NativeActualRootHonestLinear (ambientWidth label ambientWidth_exact)
open NativeRootKernelChecks (labels)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open LiteralTests (Root)

noncomputable section
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
variable (q : Root manuscriptRank manuscriptRank_gt)

local notation "D₀" => rowPairRegistry (pairedRowRegistry eq es p)
local notation "X₀" => rootInput eq es p q

private theorem code_dim :
    (D₀).codeDim = (HaltingLCS.NativeWordArrays.words 16
      (HaltingLCS.NativeLiteralBasisBridge.count (tiles eq es p))).length := rfl

theorem ambient_eq : ambientWidth X₀ = (D₀).codeDim :=
  (ambientWidth_exact X₀).trans ((register_spec eq es p).mark_width.trans
    (code_dim eq es p).symm)

theorem label_count_eq : (labels X₀).length = (D₀).width q :=
  labelCount_width eq es p q

attribute [local irreducible] pairedRowRegistry register

theorem labels_agree (i : Fin ((D₀).width q)) (j : Fin (D₀).codeDim) :
    codeVector D₀ q i j =
      label X₀ (i.cast (label_count_eq eq es p q).symm)
        (j.cast (ambient_eq eq es p q).symm) := by
  let D := D₀
  let R := pairedRowRegistry eq es p
  let r : Fin (R.rows q).length := labelOrd eq es p q ((widthOrd eq es p q).symm i)
  have h : (r : Fin (D.width q)) = i := Fin.ext rfl
  have hv := congrFun (rowPairRegistry_coordinates R q r) j
  change codeVector D q r j = NativeBinarySelection.rowVec D.codeDim ((R.rows q).get r).1 j at hv
  have hAt : codeVector D q i j = codeVector D q r j :=
    congrArg (fun k : Fin (D.width q) => codeVector D q k j) h.symm
  -- Both words read the same Boolean at the two transported Fin indices.
  refine hAt.trans (hv.trans ?_)
  simp only [label, NativeBinarySelection.rowVec, labels, rootInput,
    List.get_eq_getElem, List.getElem_map]
  rfl

theorem masses_agree (i : Fin ((D₀).width q)) :
    ((D₀).law q) i = μroot eq es p q (i.cast (label_count_eq eq es p q).symm) := by
  rw [μroot_apply]
  exact congrArg (fun k : Fin ((D₀).width q) => ((D₀).law q) k) (Fin.ext rfl)

def installation (C : NativeStableRootCode.Model (label X₀) (μroot eq es p q)) :
    NativeStableRootCode.Installation C (codeVector D₀ q) ((D₀).law q)
      (label_count_eq eq es p q) :=
  NativeStableRootCode.installation C (ambient_eq eq es p q) (label_count_eq eq es p q)
    (labels_agree eq es p q) (masses_agree eq es p q)

abbrev install (C : NativeStableRootCode.Model (label X₀) (μroot eq es p q)) :
    NativeStableRootCode.Model (codeVector D₀ q) ((D₀).law q) :=
  (installation eq es p q C).model

abbrev installGen (C : NativeStableRootCode.Model (label X₀) (μroot eq es p q)) :
    C.Gen ≃ (install eq es p q C).Gen :=
  (installation eq es p q C).toGen

end
end HaltingLCS.NativeActualPairedCoordinates

#print axioms HaltingLCS.NativeActualPairedCoordinates.installation
#print axioms HaltingLCS.NativeActualPairedCoordinates.labels_agree
#print axioms HaltingLCS.NativeActualPairedCoordinates.masses_agree
