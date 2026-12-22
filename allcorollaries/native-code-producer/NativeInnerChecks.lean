import NativeLegalLinearImage
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
set_option maxHeartbeats 360000

/-! A legal-view generator matrix becomes the actual parity-check matrix
for the inner kernel test. Reuse the binary nullspace program and finite
bilinear double orthogonal complement, not a second elimination. -/
namespace HaltingLCS.NativeInnerChecks

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeBinaryNullspace HaltingLCS.NativeBinarySelection HaltingLCS.NativeCoefficientRows
open Matrix

noncomputable section

def pairing (n : ℕ) : LinearMap.BilinForm F₂ (V n) := dotProductBilin F₂ F₂

theorem pairing_isRefl (n : ℕ) : (pairing n).IsRefl := by
  intro a b h
  change b ⬝ᵥ a = 0
  rw [dotProduct_comm]
  exact h

theorem pairing_nondegenerate (n : ℕ) : (pairing n).Nondegenerate := by
  constructor
  · intro a ha
    funext j
    change a j = 0
    have h := ha (Pi.single j 1)
    change a ⬝ᵥ Pi.single j 1 = 0 at h
    simpa only [dotProduct_single_one] using h
  · intro a ha
    funext j
    change a j = 0
    have h := ha (Pi.single j 1)
    change Pi.single j 1 ⬝ᵥ a = 0 at h
    rw [dotProduct_comm] at h
    simpa only [dotProduct_single_one] using h

theorem equations_pairing (n : ℕ) (rows : List Row) :
    equations n rows = (pairing n).orthogonal (rowSpace n rows) := by
  ext x
  exact mem_equations_span n rows x

theorem innerChecks_exact (n : ℕ) (rows : List Row) (hw : ∀ r ∈ rows, r.length = n) :
    equations n (basisProgram (n,rows)) = rowSpace n rows := by
  rw [equations_pairing n (basisProgram (n,rows)), basisProgram_span n rows hw,
    equations_pairing n rows, (pairing n).orthogonal_orthogonal (pairing_nondegenerate n) (pairing_isRefl n)]

theorem innerChecks_rows (n : ℕ) (rows : List Row) :
    (basisProgram (n,rows)).length ≤ n := by
  have h := (basisProgram_independent n rows).fintype_card_le_finrank
  simpa using h

theorem image_innerChecks_exact (x : NativeLegalLinearImage.Input)
    (hm : ∀ r ∈ x.2.1, r.length = x.1)
    (hc : ∀ r ∈ x.2.2, r.length = x.1) :
    equations x.2.2.length
      (basisProgram (x.2.2.length,NativeLegalLinearImage.imageBasis x)) =
      (equations x.1 x.2.1).map (NativeLegalLinearImage.readout x.1 x.2.2) := by
  obtain ⟨n,mat,cols⟩ := x
  have hw (r : Row) (hr : r ∈ NativeLegalLinearImage.imageBasis (n,mat,cols)) : r.length = cols.length :=
    (scan_bounded cols.length (NativeLegalLinearImage.mappedRows (n,mat,cols))).2.2.2 r hr
  exact (innerChecks_exact cols.length _ hw).trans (NativeLegalLinearImage.imageBasis_span n mat cols hm hc)

end
end HaltingLCS.NativeInnerChecks

#print axioms HaltingLCS.NativeInnerChecks.innerChecks_exact
#print axioms HaltingLCS.NativeInnerChecks.image_innerChecks_exact
