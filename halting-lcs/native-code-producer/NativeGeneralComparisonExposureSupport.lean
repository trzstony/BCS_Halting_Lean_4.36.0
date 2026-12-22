import NativeGeneralComparisonCVYLaw
import NativeCVYOccurrenceSupport
import NativeCVYHonestState

/-! Every *emitted*, positive raw occurrence has typed visible keys.
The support argument works after collisions: no inverse of exposure is
claimed. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY
open NativeCVYDrawTransport (drawFrom)
open NativeCVYIndexedLaw (Codes drawCode weightedOuter)
open NativeCVYConcreteCodes (codes)
open NativeCVYConcreteExposure (realTest expose_exact realAliceKey realBobKey)
open NativeCVYOccurrenceLaw (expectation mass)
open NativeCVYOccurrenceSupport (PositiveMass draws_positive)
open NativeRootMassArithmetic (Fraction)
open NativeCVYDrawOccurrences (PointMass Occurrence draws)
open NativeCVYInventory (countsOf)
open NativeCVYPackets (expose)
open NativeCVYHonestState (actualGeom)
open NativeCVYDensePackets (denseIndexedDraws withLocations)
open NativeCVYPacketProducer (indexedDraws)
open NativeCVYPrepared (prepare preparedDraws)
open NativeCVYGeometryExact (Selected)
open NativeCVYDenseLocations (nativeLocations concreteLocations)
open NativeCVYTestExposure (nativeTest)
open NativeCVYLines (manuscriptFieldBits)
open NativeConcreteKernel (K)
open ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

private theorem list_sum_pos_at {A : Type} (xs : List A) (f : A → ℝ)
    (hn : ∀ a ∈ xs, 0 ≤ f a) {a : A} (ha : a ∈ xs) (h : 0 < f a) :
    0 < (xs.map f).sum := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have hb := hn b (List.mem_cons_self ..)
    have htail : ∀ c ∈ xs, 0 ≤ f c := fun c hc => hn c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · have he : 0 ≤ (xs.map f).sum := List.sum_nonneg (fun z hz => by
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
        exact htail c hc)
      exact add_pos_of_pos_of_nonneg h he
    · exact add_pos_of_nonneg_of_pos hb (ih htail ha)

/-- A positive occurrence in an exact finite weighted pushforward has a source. -/
private theorem positiveAtom_has_preimage {X Y : Type} [Fintype X] [DecidableEq Y]
    (p : PMF X) (encode : X → Y) (xs : List (Y × Fraction))
    (hLaw : ∀ f : Y → ℝ, expectation xs f = bitRealExpect p (f ∘ encode))
    (d : Y × Fraction) (hd : d ∈ xs) (hMass : PositiveMass d.2) :
    ∃ v, encode v = d.1 := by
  classical
  let f (r : Y) : ℝ := if r = d.1 then 1 else 0
  have he := hLaw f
  let g (z : Y × Fraction) : ℝ := mass z.2 * f z.1
  have hNonneg (z : Y × Fraction) (_ : z ∈ xs) : 0 ≤ g z := by
    change 0 ≤ mass z.2 * f z.1
    exact mul_nonneg (by unfold mass; positivity) (by dsimp only [f]; split <;> norm_num)
  have hPos : 0 < g d := by
    have hdPos : 0 < mass d.2 := by
      unfold mass
      exact div_pos (by exact_mod_cast hMass.1) (by exact_mod_cast hMass.2)
    simpa only [g, f, ite_eq_left (rfl : d.1 = d.1), ite_true, mul_one] using hdPos
  have hSum : 0 < (xs.map g).sum := list_sum_pos_at xs g hNonneg (a := d) hd hPos
  have pref : 0 < expectation xs f := hSum
  by_contra h
  have hz : f ∘ encode = fun _ => 0 := by
    funext v
    have hv : encode v ≠ d.1 := fun hv => h ⟨v,hv⟩
    simp only [Function.comp_apply, f, ite_eq_right hv]
  rw [hz, Weighted.realExpect_const] at he
  exact pref.ne' he

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (P : Selected n)
local notation "M" => P.modulus
local notation "F₀" => K M
local notation "m₀" => bitOuterDim n
local notation "s₀" => bitInnerDim n

local instance : Fact (Irreducible (Modulus M)) := ⟨P.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨P.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits n) := ⟨P.degree⟩

theorem emittedDraw_has_typedExposure (ps : List PointMass) (μ : PMF (Fin n))
    (hμ : ∀ f : ℕ → ℝ, expectation ps f = bitRealExpect μ (fun i => f i.val))
    (hden : ∀ u ∈ ps, 0 < u.2.2) (d : Occurrence) (hd : d ∈ denseIndexedDraws (n,ps)) :
    ∃ t : BitTest F₀ n m₀ s₀, expose (actualGeom n,d.1) = realTest P t := by
  classical
  let E : Codes F₀ m₀ s₀ (countsOf (actualGeom n)) := codes P (nativeLocations n)
  let T : PMF (BitDraw F₀ n m₀ s₀) :=
    drawFrom (weightedOuter (F := F₀) μ (bitOuterDim_pos n)) (bitInnerDim_pos n)
  simp only [denseIndexedDraws, Function.comp_apply, indexedDraws, withLocations,
    preparedDraws, prepare] at hd
  change d ∈ draws (countsOf (actualGeom n),ps) at hd
  have hLaw (f : NativeCVYDrawOccurrences.Outer × NativeCVYDrawOccurrences.Local → ℝ) :
      expectation (draws (countsOf (actualGeom n),ps)) f =
        bitRealExpect T (f ∘ drawCode E) :=
    NativeCVYIndexedLaw.draws_fullLaw E ps μ (bitOuterDim_pos n) (bitInnerDim_pos n) hμ f
  obtain ⟨v,hv⟩ := positiveAtom_has_preimage T (drawCode E) _ hLaw d hd
    (draws_positive _ hden d hd)
  let t := nativeTest M (concreteLocations M : Fin n → Point F₀ m₀) v
  refine ⟨t,?_⟩
  have ho := expose_exact P v
  change expose (actualGeom n,drawCode E v) = realTest P t at ho
  rw [hv] at ho
  exact ho

theorem emittedDraw_typedKeys (ps : List PointMass) (μ : PMF (Fin n))
    (hμ : ∀ f : ℕ → ℝ, expectation ps f = bitRealExpect μ (fun i => f i.val))
    (hden : ∀ u ∈ ps, 0 < u.2.2) (d : Occurrence) (hd : d ∈ denseIndexedDraws (n,ps)) :
    (expose (actualGeom n,d.1)).1.1 ∈ Set.range (realAliceKey P) ∧
      (expose (actualGeom n,d.1)).1.2 ∈ Set.range (realBobKey P) := by
  obtain ⟨t,ht⟩ := emittedDraw_has_typedExposure P ps μ hμ hden d hd
  rw [ht]
  rcases t with ⟨a,b,u⟩ | ⟨a,i⟩
  · exact ⟨⟨a,rfl⟩,⟨.inl b,rfl⟩⟩
  · exact ⟨⟨a,rfl⟩,⟨.inr i,rfl⟩⟩

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.emittedDraw_has_typedExposure
#print axioms HaltingLCS.NativeGeneralComparison.emittedDraw_typedKeys
