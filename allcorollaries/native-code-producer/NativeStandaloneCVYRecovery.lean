import NativeStandaloneCVY
import NativeStandaloneCVYColumns

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCVY

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Weighted
open CVYBase (maxDensity)
open MixedBlock Cslib.Quantum StrategyMatrix
open NativeCVYLines NativeCVYGeometryExact NativeCVYDenseLocations
open NativeConcreteKernel (K lambda)
open NativeCVYConcreteExposure NativeCVYPackets
open NativeCVYFullPacketLaw NativeCVYOccurrenceLaw
open NativeRootMassArithmetic (Fraction)
open NativeCVYComparisonMaps NativeCVYIndexedLaw NativeCVYDrawTransport
open NativeCVYTestExposure
open ProjectionPCPFieldBitNativeCodec (Modulus)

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
def out {k : ℕ} (w : Fin k → Fraction) : List (PacketCore × Fraction) :=
  (compile (List.ofFn w)).2.map (fun q => (packetCore q,q.2.2.2))

attribute [local irreducible] compile


variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

/-- Same-state soundness of the executable table against arbitrary POVMs
depending only on their visible numerical question; the designated bit
readout is the original POVM at each name, not a remapped outcome. -/
theorem emitted_recovery (w : Fin n → Fraction) (ξ : PMF (Fin n))
    (hξ : ∀ i, mass (w i) = (ξ i).toReal)
    (A : ℕ → POVM (Coefficients F₀ s₀) D) (B : ℕ → POVM F₀ D)
    (Bob : ℕ → POVM Bit D) :
    ∃ P : POVM (Fin n → Bit) D, EndToEnd.IsProjPOVM P ∧
      EndToEnd.IsProjPOVM (transposePOVM P) ∧
      prob (maxDensity D) P (transposePOVM P) (· ≠ ·) = 0 ∧
      bitRealExpect ξ (fun i => prob (maxDensity D) P (Bob (bobBitID i.val)) (fun a y => a i ≠ y))
        ≤ soundnessConstant * expectation (out w) (packetLoss S A B Bob) := by
  have he := exactLaw S w ξ hξ (packetLoss S A B Bob)
  rw [drawFrom_weighted] at he
  change expectation (out w) _ = bitRealExpect
    (Weighted.testLaw ξ loc (manuscriptDim_pos (n,false)) (manuscriptDim_pos (n,true))) _ at he
  have hi : packetLoss S A B Bob ∘ compileTestCore (n := n) ∘ realTest S ∘
      reparamTest M (actualReparam M) =
    cvyQuantumLoss (maxDensity D) (lambda M (fieldBits_pos (n := n)))
      (A ∘ fun a => aliceID (realAliceKey S a)) (B ∘ fun b => bobID (realBobFieldKey S b))
      (Bob ∘ fun i : Fin n => bobBitID i.val) ∘ reparamTest M (actualReparam M) := by
    funext t
    exact core_loss S A B Bob _
  rw [he]
  rw [hi]
  exact reparam_soundness S ξ _ _ _

end
end HaltingLCS.NativeStandaloneCVY

#print axioms HaltingLCS.NativeStandaloneCVY.emitted_recovery
