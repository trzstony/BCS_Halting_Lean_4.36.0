import NativeInnerChecks
import NativeLegalViewPackets

/-! Feed the actual first-layer image's parity checks to the inner tester,
preserving repeated local readout slots and the original outer draw mass. -/
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace HaltingLCS.NativeNestedKernelInput

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeBinaryNullspace HaltingLCS.NativeBinarySelection
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac)
open HaltingLCS.NativeLegalViewPackets

abbrev OrderedView := ℕ × (List ℕ × (List Row × Fraction))
def encOrderedView : OrderedView ↪ List Bool :=
  encPair encNat (encPair (encList encNat) (encPair eRows encFrac))

def innerData (v : CoefficientView) : OrderedView :=
  (v.2.1,v.2.2.1,basisProgram (v.2.2.1.length,(computeView v).2.2.2.1),v.2.2.2.2)

theorem innerData_polytime : ComputableInPolyTime innerData encCoefficientView encOrderedView := by
  have h : ComputableInPolyTime (id : CoefficientView → CoefficientView)
      encCoefficientView encCoefficientView := id'
  have hn := (length_list encNat).comp h.snd'.snd'.fst'
  have hb := (computeView_polytime.comp h).snd'.snd'.snd'.fst'
  exact h.snd'.fst'.prod (h.snd'.snd'.fst'.prod
    ((basisProgram_polytime.comp (hn.prod hb)).prod h.snd'.snd'.snd'.snd'))

theorem innerData_law (v : CoefficientView) :
    (innerData v).1 = v.2.1 ∧ (innerData v).2.1 = v.2.2.1 ∧
      (innerData v).2.2.2 = v.2.2.2.2 :=
  ⟨rfl,rfl,rfl⟩

theorem innerData_rows (v : CoefficientView) :
    (innerData v).2.2.1.length ≤ v.2.2.1.length :=
  NativeInnerChecks.innerChecks_rows _ _

theorem innerData_legal (v : CoefficientView)
    (hl : v.2.2.1.length = v.2.2.2.1.2.2.length)
    :
    equations v.2.2.1.length (innerData v).2.2.1 =
      rowSpace v.2.2.1.length (computeView v).2.2.2.1 := by
  apply NativeInnerChecks.innerChecks_exact
  intro r hr
  rw [hl]
  exact (scan_bounded _ (NativeLegalLinearImage.mappedRows v.2.2.2.1)).2.2.2 r hr

/-- The second kernel tests precisely the image of the first coefficient
constraints under the actual ordered readout. This specialized statement
keeps the common slot count definitionally equal on both sides. -/
theorem innerData_image (budget key : ℕ) (slots : List ℕ)
    (n : ℕ) (mat cols : List Row) (w : Fraction)
    (hl : slots.length = cols.length)
    (hm : ∀ r ∈ mat, r.length = n) (hc : ∀ r ∈ cols, r.length = n) :
    equations cols.length (innerData (budget,key,slots,(n,mat,cols),w)).2.2.1 =
      (equations n mat).map (NativeLegalLinearImage.readout n cols) := by
  change equations cols.length (basisProgram (slots.length,NativeLegalLinearImage.imageBasis (n,mat,cols))) = _
  rw [hl]
  exact NativeInnerChecks.image_innerChecks_exact (n,mat,cols) hm hc

end HaltingLCS.NativeNestedKernelInput

#print axioms HaltingLCS.NativeNestedKernelInput.innerData_polytime
#print axioms HaltingLCS.NativeNestedKernelInput.innerData_legal
#print axioms HaltingLCS.NativeNestedKernelInput.innerData_image
