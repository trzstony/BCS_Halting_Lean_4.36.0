import NativeStandaloneCVYHonest
import NativeStandaloneCVYColumns
import NativeStandaloneCVY

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeStandaloneCVY

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Weighted
open CVYBase (maxDensity)
open MixedBlock Cslib.Quantum StrategyMatrix
open NativeCVYLines NativeCVYGeometryExact NativeCVYDenseLocations
open NativeConcreteKernel (K lambda)
open NativeCVYHonestConcrete (aliceLinear bobLinear)
open NativeCVYConcreteExposure NativeCVYPackets
open NativeCVYFullPacketLaw NativeCVYOccurrenceLaw
open NativeRootMassArithmetic (Fraction)
open NativeCVYIndexedLaw NativeCVYDrawTransport NativeCVYTestExposure
open ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section
open Finset Matrix
open scoped ComplexOrder Kronecker
/-- A deterministic answer is projective on the one-dimensional local space. -/
private def deterministic {A : Type} [Fintype A] [DecidableEq A] (a : A) : POVM A Unit where
  effect b := if b = a then 1 else 0
  posSemidef b := by
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  sum_effect := by simp

open scoped Classical in
private theorem prob_deterministic {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (a : A) (b : B) (p : A → B → Prop) :
    MixedBlock.prob (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) (deterministic a) (deterministic b) p =
      if p a b then 1 else 0 := by
  classical
  unfold MixedBlock.prob
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp [deterministic]
    · intro j _ hj
      simp [deterministic, hj]
    · simp
  · intro i _ hi
    simp [deterministic, hi]
  · simp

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
local notation "names" => (fun a => aliceID (realAliceKey S a))
local notation "fields" => (fun b => bobID (realBobFieldKey S b))
local notation "bits" => (fun (i : Fin n) => bobBitID (Fin.val i))
local notation "L" => (lambda M (fieldBits_pos (n := n)))
attribute [local irreducible] compile

def numericAliceHonest : ℕ → ((Fin n → Bit) →ₗ[Bit] Coefficients F₀ s₀) :=
  Function.extend names (aliceLinear S) (fun _ => 0)

def numericFieldHonest : ℕ → ((Fin n → Bit) →ₗ[Bit] F₀) :=
  Function.extend fields (bobLinear S) (fun _ => 0)

def numericBitHonest : ℕ → ((Fin n → Bit) →ₗ[Bit] Bit) :=
  Function.extend bits (fun i => LinearMap.proj i) (fun _ => 0)

theorem numericAlice_at (a : AliceQuestion F₀ n m₀ s₀) :
    numericAliceHonest S (names a) = aliceLinear S a :=
  (aliceID_injective.comp (realAliceKey_injective S)).extend_apply _ _ _

theorem numericField_at (b : BobFieldQuestion F₀ n m₀ s₀) :
    numericFieldHonest S (fields b) = bobLinear S b :=
  (bobID_injective.comp (realBobFieldKey_injective S)).extend_apply _ _ _

theorem numericBit_at (i : Fin n) :
    numericBitHonest (n := n) (bits i) = LinearMap.proj i := by
  have h : Function.Injective bits := by
    intro i j hij
    exact Fin.ext (Sum.inr.inj (Sum.inr.inj (bobID_injective hij)))
  exact h.extend_apply _ _ _

private theorem unit_density : maxDensity Unit = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i; cases j; cases k; cases l
  simp [maxDensity,Matrix.vecMulVec_apply,maxEntangled_apply]

/-- Linear numerical answer maps win the entire emitted game. -/
theorem emitted_perfect (w : Fin n → Fraction) (ξ : PMF (Fin n))
    (hξ : ∀ i, mass (w i) = (ξ i).toReal) (a : Fin n → Bit) :
    expectation (((compile (List.ofFn w)).2).map (fun q => (packetCore q,q.2.2.2)))
      (packetLoss S (fun t => deterministic (numericAliceHonest S t a))
        (fun t => deterministic (numericFieldHonest S t a))
        (fun t => deterministic (numericBitHonest (n := n) t a))) = 0 := by
  let A := fun t => deterministic (numericAliceHonest S t a)
  let B := fun t => deterministic (numericFieldHonest S t a)
  let Bob := fun t => deterministic (numericBitHonest (n := n) t a)
  rw [exactLaw S w ξ hξ]
  let q := weightedOuter (F := F₀) ξ (manuscriptDim_pos (n,false))
  let h := manuscriptDim_pos (n,true)
  have he : packetLoss S A B Bob ∘ compileTestCore (n := n) ∘ realTest S ∘
      reparamTest M (actualReparam M) =
    (cvyQuantumLoss (maxDensity Unit) L (A ∘ names) (B ∘ fields) (Bob ∘ bits)) ∘
      reparamTest M (actualReparam M) := by
    funext t
    exact core_loss S A B Bob _
  rw [he, ← bitRealExpect_map, ← nativeTestLaw_transport M loc q h, bitRealExpect_map]
  have hz (d : BitDraw F₀ n m₀ s₀) :
      cvyQuantumLoss (maxDensity Unit) L (A ∘ names) (B ∘ fields) (Bob ∘ bits)
        (nativeTest M loc d) = 0 := by
    have hd := honest_linear_native S a d
    generalize nativeTest M loc d = t at hd ⊢
    rcases t with ⟨aa,bb,u⟩ | ⟨aa,i⟩
    · simp only [bitAccepts] at hd
      simp [cvyQuantumLoss,Function.comp_apply,A,B,numericAlice_at,numericField_at,
        unit_density,prob_deterministic,hd]
    · simp only [bitAccepts] at hd
      simp [cvyQuantumLoss,Function.comp_apply,A,Bob,numericAlice_at,numericBit_at,
        unit_density,prob_deterministic,hd]
  have hz' : (cvyQuantumLoss (maxDensity Unit) L (A ∘ names) (B ∘ fields) (Bob ∘ bits)) ∘
      nativeTest M loc = fun _ => 0 := funext hz
  rw [hz']
  simp [bitRealExpect]

end
end HaltingLCS.NativeStandaloneCVY

#print axioms HaltingLCS.NativeStandaloneCVY.emitted_perfect
