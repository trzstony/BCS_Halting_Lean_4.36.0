import NativeLegalCoordinates
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewModel

/-! Instead of identifying a whole dense assignment with the analytic
glue, one can take the linear extension of the actual emitted basis
rows. Legality and designated-bit fidelity then extend from basis rows
by the legal subspace and linearity. -/
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSCodeView (Views Word restrict)
open NativeCoefficientRows (Row)
open NativeBinarySelection (rowVec rowFamily)
open NativeLegalCoordinates (linearAnswer linearAnswer_as_sum)
open Matrix
open scoped BigOperators

noncomputable section

abbrev recordedLinear (n : ℕ) (ws : List Row) :
    Word ws.length →ₗ[ZMod 2] Word n := linearAnswer ws n

theorem recordedLinear_single (n : ℕ) (ws : List Row)
    (hWidth : ∀ b ∈ ws, b.length = n) (i : Fin ws.length) :
    recordedLinear n ws (Pi.single i 1) = rowVec n (ws.get i) := by
  change linearAnswer ws n (Pi.single i 1) = _
  rw [linearAnswer_as_sum ws n hWidth]
  classical
  rw [Finset.sum_eq_single i]
  · simp [rowFamily]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  · simp

theorem recordedLinear_legal {n : ℕ} {R : Type} (V : Views n R) (ws : List Row)
    (hWidth : ∀ b ∈ ws, b.length = n)
    (hLegal : ∀ (i : Fin ws.length) r, restrict V r (rowVec n (ws.get i)) ∈ V.legal r)
    (a : Word ws.length) (r : R) :
    restrict V r (recordedLinear n ws a) ∈ V.legal r := by
  have he : restrict V r (recordedLinear n ws a) =
      ∑ i, a i • restrict V r (rowVec n (ws.get i)) := by
    unfold recordedLinear
    rw [linearAnswer_as_sum ws n hWidth]
    funext j
    simp [restrict,Finset.sum_apply,rowFamily]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (hLegal i r)

theorem recordedLinear_designated {n l : ℕ} (ws : List Row)
    (hWidth : ∀ b ∈ ws, b.length = n)
    (input : Fin l → Fin n) (v : Fin l → Word ws.length)
    (hInput : ∀ (i : Fin ws.length) j, rowVec n (ws.get i) (input j) = v j i)
    (a : Word ws.length) (j : Fin l) :
    recordedLinear n ws a (input j) = a ⬝ᵥ v j := by
  unfold recordedLinear
  rw [linearAnswer_as_sum ws n hWidth]
  simp only [Finset.sum_apply,rowFamily,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun b => a i * b) (hInput i j)

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.recordedLinear_single
#print axioms HaltingLCS.NativeGeneralComparison.recordedLinear_legal
#print axioms HaltingLCS.NativeGeneralComparison.recordedLinear_designated
