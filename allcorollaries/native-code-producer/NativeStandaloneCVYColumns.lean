import NativeActualComparisonColumns
import NativeCVYFullPacketLaw
import NativeStandaloneCVYQuantum

set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCVY

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open CVYBase (Bits maxDensity)
open MixedBlock Cslib.Quantum
open NativeCVYLines NativeCVYGeometryExact
open NativeConcreteKernel (K lambda wire)
open NativeCVYConcreteExposure NativeCVYPackets
open NativeCVYComparisonMaps NativeCVYFullPacketLaw
open NativeActualComparisonChart NativeOrderedViewFidelity
open HaltingLCSCodeView
open ProjectionPCPFieldBitNativeCodec (Modulus)
open scoped BigOperators

noncomputable section
attribute [local instance] NativeConcreteKernel.nativeFintype
  NativeConcreteKernel.nativeDecEq NativeCVYDrawTransport.nativeCharP

/-- A binary linear map is uniquely determined by the emitted columns. -/
theorem column_injective (a b : ℕ) :
    Function.Injective (fun L : Bits (Fin a) →ₗ[Bit] Bits (Fin b) => columns L id id) := by
  intro L R h
  have he (i : Fin a) : L (Pi.single i 1) = R (Pi.single i 1) := by
    funext j
    have hc := congrFun (List.ofFn_injective h) i
    have hv := congrFun (List.ofFn_injective hc) j
    have hz : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases hz (L (Pi.single i 1) j) with hL | hL <;>
      rcases hz (R (Pi.single i 1) j) with hR | hR <;> simp_all
  apply LinearMap.ext
  intro x
  funext j
  have hx : x = ∑ i : Fin a, x i • (Pi.single i 1 : Bits (Fin a)) := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro i _ hne
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · simp
  calc
    _ = L (∑ i : Fin a, x i • Pi.single i 1) j := congrArg (fun z => L z j) hx
    _ = R (∑ i : Fin a, x i • Pi.single i 1) j := by simp only [map_sum,map_smul,he]
    _ = _ := congrArg (fun z => R z j) hx.symm

def decodeColumns (a b : ℕ) (C : List (List Bool)) : Bits (Fin a) →ₗ[Bit] Bits (Fin b) := by
  classical
  exact if h : ∃ L : Bits (Fin a) →ₗ[Bit] Bits (Fin b), columns L id id = C then h.choose else 0

theorem decodeColumns_exact {a b : ℕ} (L : Bits (Fin a) →ₗ[Bit] Bits (Fin b)) :
    decodeColumns a b (columns L id id) = L := by
  unfold decodeColumns
  let h : ∃ R : Bits (Fin a) →ₗ[Bit] Bits (Fin b), columns R id id = columns L id id :=
    ⟨L,rfl⟩
  rw [dite_eq_left h]
  exact column_injective a b h.choose_spec

variable {n : ℕ} (S : Selected n)
local notation "M" => S.modulus
local notation "F₀" => K M
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "e₀" => manuscriptFieldBits n
local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = e₀) := ⟨S.degree⟩

def noViews (n : ℕ) : Views n Empty where
  width := Empty.elim
  positive := fun r => nomatch r
  index := fun r => nomatch r
  legal := fun r => nomatch r

local notation "v₀" => noViews n

def numericBit : Bit ≃ₗ[Bit] Bits (Fin 1) :=
  (LinearEquiv.funUnique (Fin 1) Bit Bit).symm

theorem numericBit_apply (x : Bit) (i : Fin 1) : numericBit x i = x := rfl

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

/-- The emitted-test rejection rule uses only public question names and its
two serialized comparison matrices. Bob answers a bit on designated
questions and a residue field element elsewhere. -/
def packetLoss (A : ℕ → POVM (Coefficients F₀ s₀) D) (B : ℕ → POVM F₀ D)
    (Bob : ℕ → POVM Bit D) (p : PacketCore) : ℝ :=
  let a := p.1.1
  let b := p.1.2
  let matrices := p.2.2
  if b ∈ Set.range (fun i : Fin n => bobBitID i.val) then
    prob (maxDensity D) (A a) (Bob b) (fun c y =>
      decodeColumns ((s₀+1)*e₀) 1 matrices.1 (coefficientCoordinates M s₀ c) ≠
      decodeColumns 1 1 matrices.2 (numericBit y))
  else
    prob (maxDensity D) (A a) (B b) (fun c y =>
      decodeColumns ((s₀+1)*e₀) e₀ matrices.1 (coefficientCoordinates M s₀ c) ≠
      decodeColumns e₀ e₀ matrices.2 (fieldCoordinates M y))

open NativeCVYPointLookup NativeCVYInventory NativeCVYExposureGeometry
open NativeCVYDenseLocations ProjectionPCPFieldBitNativeCodec
open NativeCodeFourierTickets (Questions)
open NativeRootMassArithmetic (Fraction)
open NativeGeneralComparison

local notation "names" => (fun a => aliceID (realAliceKey S a))
local notation "fields" => (fun b => bobID (realBobFieldKey S b))

theorem decode_pulled {a b : ℕ} (L : Bits (Fin a) →ₗ[Bit] Bits (Fin b)) :
    decodeColumns a b (NativeCodePulledMasks.columns L) = L := by
  have h := columns_numeric L (Equiv.refl _) (Equiv.refl _)
  change columns L id id = NativeCodePulledMasks.columns L at h
  rw [← h,decodeColumns_exact]

theorem core_loss (A : ℕ → POVM (Coefficients F₀ s₀) D) (B : ℕ → POVM F₀ D)
    (Bob : ℕ → POVM Bit D) (t : BitTest F₀ n m₀ s₀) :
    packetLoss S A B Bob (compileTestCore (n := n) (realTest S t)) =
      cvyQuantumLoss (maxDensity D) (lambda M (fieldBits_pos (n := n)))
        (A ∘ names) (B ∘ fields) (Bob ∘ fun i : Fin n => bobBitID i.val) t := by
  classical
  let v := noViews n
  let views : Empty → NativeLegalViewPackets.CoefficientView := Empty.elim
  let w : ∀ r, Witness v r (views r) := fun r => nomatch r
  let hw : ∀ r, (views r).2.2.2.1.2.2.length = (views r).2.2.1.length := fun r => nomatch r
  let he := fieldBits_pos (n := n)
  let C := chart M v s₀ views w hw he
  let locs := nativeLocations n
  have hf := params_exact S locs
  have hs := innerDim_exact (n := n) locs
  rcases t with ⟨a,b,u⟩ | ⟨a,i⟩
  · let t : CombinedTest v F₀ m₀ s₀ := .inl (.inl (a,b,u))
    have hn : bobID (realBobFieldKey S b) ∉ Set.range (fun i : Fin n => bobBitID i.val) := by
      rintro ⟨i,hi⟩
      have hb : bobID (realBobKey S (.inl b)) = bobID (realBobKey S (.inr i)) := hi.symm
      exact Sum.inl_ne_inr (realBobKey_injective S (bobID_injective hb))
    have hp := scalar_packet M v s₀ views w hw he a b u
      (aliceID (realAliceKey S a),bobID (realBobFieldKey S b)) (maskBudget n) (1,1)
    unfold compileTestCore
    simp only [realTest]
    rw [hf,hs,hp]
    simp only [packetLoss,packetCore,cvyQuantumLoss,Function.comp_apply]
    dsimp only [chart,IxA,IxB,IxW,combinedAlice,combinedBob]
    rw [ite_eq_right hn]
    rw [decode_pulled,decode_pulled]
    congr 1
    funext c y
    change (fieldCoordinates M (scalarRead s₀ u ((coefficientCoordinates M s₀).symm
      (coefficientCoordinates M s₀ c))) ≠ fieldCoordinates M y) =
      (coefficientEval s₀ u c ≠ y)
    rw [LinearEquiv.symm_apply_apply]
    exact propext (not_congr (fieldCoordinates M).injective.eq_iff)
  · let t : CombinedTest v F₀ m₀ s₀ := .inl (.inr (a,i))
    have hi : bobBitID i.val ∈ Set.range (fun j : Fin n => bobBitID j.val) := ⟨i,rfl⟩
    have hp := bit_packet M v s₀ views w hw he a i (0 : F₀)
      (aliceID (realAliceKey S a),bobBitID i.val) (maskBudget n) (1,1)
    unfold compileTestCore
    simp only [realTest]
    rw [hf,hs,show bobID (.inr (.inr i.val)) = bobBitID i.val from rfl,hp]
    simp only [packetLoss,packetCore,cvyQuantumLoss,Function.comp_apply]
    dsimp only [chart,IxA,IxB,IxW,combinedAlice,combinedBob]
    rw [ite_eq_left hi]
    rw [decode_pulled,decode_pulled]
    congr 1
    funext c y
    have ht : ∀ x y : Bit, (fun _ : Fin 1 => x) = (fun _ : Fin 1 => y) ↔ x = y := by
      intro x y
      exact ⟨fun h => congrFun h 0,fun h => h ▸ rfl⟩
    change ((fun _ : Fin 1 => lambda M he (coefficientEval s₀ 0
      ((coefficientCoordinates M s₀).symm (coefficientCoordinates M s₀ c)))) ≠
      (fun _ : Fin 1 => y)) = (lambda M he (coefficientEval s₀ 0 c) ≠ y)
    rw [LinearEquiv.symm_apply_apply]
    exact propext (not_congr (ht (lambda M he (coefficientEval s₀ 0 c)) y))

end
end HaltingLCS.NativeStandaloneCVY

#print axioms HaltingLCS.NativeStandaloneCVY.core_loss
