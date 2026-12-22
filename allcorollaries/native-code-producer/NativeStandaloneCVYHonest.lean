import NativeStandaloneCVYQuantum
import NativeCVYHonestSemantics
import NativeCVYConcreteKeys

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCVY
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open NativeCVYLines NativeCVYGeometryExact NativeCVYDenseLocations
open NativeCVYHonestConcrete
open NativeCVYTestExposure
open NativeConcreteKernel (K lambda lambda_one)
open NativeCVYPackets (aliceID bobID bobBitID)
open NativeCVYConcreteExposure
open ProjectionPCPFieldBitNativeCodec (Modulus)
open NativeBinarySelection (rowVec)
open NativeKernelPaddedInterpolation (Word)

noncomputable section
attribute [local instance] NativeConcreteKernel.nativeFintype
  NativeConcreteKernel.nativeDecEq NativeCVYDrawTransport.nativeCharP

variable {n : ℕ} (S : Selected n)
local notation "M" => S.modulus
local notation "F₀" => K M
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "e₀" => manuscriptFieldBits n
local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = e₀) := ⟨S.degree⟩
local notation "loc" => (concreteLocations M : Fin n → Point F₀ m₀)

private theorem rowVec_surj : Function.Surjective (rowVec n : Word → (Fin n → Bit)) := by
  intro w
  refine ⟨List.ofFn (fun i => decide (w i = 1)),?_⟩
  have h := NativeBinarySelection.rowVec_getElem (n := n)
    (r := List.ofFn (fun i => decide (w i = 1))) (by simp)
  funext i
  rw [h i]
  rw [List.getElem_ofFn]
  have hb : w i = 0 ∨ w i = 1 := by
    exact (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (w i)
  rcases hb with hp | hp <;> simp [hp,NativeBinarySelection.bitValue]

theorem honest_linear_native (w : Fin n → Bit) (d : BitDraw F₀ n m₀ s₀) :
    bitAccepts (lambda M (fieldBits_pos (n := n))) (fun a => aliceLinear S a w)
      (fun b => bobLinear S b w) w (nativeTest M loc d) := by
  obtain ⟨bits,rfl⟩ := rowVec_surj w
  simpa only [aliceLinear_eval,bobLinear_eval] using
    mathematical_accepts S bits (lambda M (fieldBits_pos (n := n)))
      (lambda_one M (fieldBits_pos (n := n))) d

end
end HaltingLCS.NativeStandaloneCVY
#print axioms HaltingLCS.NativeStandaloneCVY.honest_linear_native
