import NativeKernelDrawSemantics
import NativeKernelRealDrawLaw

/-! Upgrade the ordered-list arithmetic to the exact original finite
three-way kernel law. The equations here are equalities of all real
test expectations; no assumptions about a particular strategy enter. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeKernelDrawFaithful

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY CVY.Weighted
open HaltingLCS.NativeKernelDraws HaltingLCS.NativeKernelDrawSemantics
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeFieldMasks
open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelResources (profile profile_exact)
open HaltingLCS.NativeCVYLines (ordinaryLines canonicalPair)
open HaltingLCS.NativeKernelRealDrawLaw (expect value)
open HaltingLCSKernelSampler ProjectionPCPFieldBitNativeCodec
open scoped BigOperators

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n)
local notation "k" => fieldWidth (kernelTarget n)
local notation "M" => S.modulus
local notation "F" => K M
local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = k) := ⟨S.degree⟩

local notation "d" => dimension (n := n) true
local notation "a" => dimension (n := n) false
local notation "R" => Query F (Pt F a) d n

def radix {m : ℕ} (f : Pt F m) : ℕ := (CanonicalVerifierLines.pointLabel (label M) f).val

def expose : R → Draw
  | .inl l => (0,(canonicalPair M S.monic S.degree l).1,(canonicalPair M S.monic S.degree l).2)
  | .inr (.inl (z,w)) => (1,radix S z,radix S w)
  | .inr (.inr (i,w)) => (2,i.val,radix S w)

theorem expose_injective : Function.Injective (expose S) := by
  have hr {m : ℕ} : Function.Injective (radix S (m := m)) :=
    Fin.val_injective.comp (CanonicalVerifierLines.pointLabel (label M)).injective
  intro u v he
  rcases u with l | (⟨p,w⟩ | ⟨i,w⟩) <;>
    rcases v with l' | (⟨p',w'⟩ | ⟨i',w'⟩) <;> simp only [expose,Prod.mk.injEq] at he ⊢
  all_goals try omega
  · apply congrArg Sum.inl
    exact ProjectionPCPFieldBitLinePacking.lineCode_injective (label M)
      (Prod.ext (Fin.ext he.2.1) (Fin.ext he.2.2))
  · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (hr he.2.1) (hr he.2.2))
  · exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext (Fin.ext he.2.1) (hr he.2.2))

theorem partialNames_exact (ds : List ℕ) :
    partialNames ds = ds.map (fun j => (j,1,ds.length)) := rfl

theorem weightedNames_exact (μs : Fin n → HaltingLCS.NativeRootMassArithmetic.Fraction) :
    weightedNames (List.ofFn μs) = List.ofFn (fun j : Fin n => (j.val, μs j)) := by
  unfold weightedNames
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_map,List.getElem_ofFn,List.getElem_zipIdx]
  simp

theorem line_expect (f : Draw → ℝ)
    (hline : ∀ (i : Fin (ordinaryLines (profile (n,true))).length),
      (ordinaryLines (profile (n,true))).get i =
        canonicalPair M S.monic S.degree (lineEquiv S true i)) :
    (((ordinaryLines (profile (n,true))).map fun x => f (0,x.1,x.2)).sum) /
        (ordinaryLines (profile (n,true))).length =
      𝔼 l : LocalVerifierSampler.Line F d, f (expose S (.inl l)) := by
  let xs := ordinaryLines (profile (n,true))
  let g := fun x : NativeCVYLines.PairCode => f (0,x.1,x.2)
  have hm : (xs.map g).sum = ∑ i : Fin xs.length, g (xs.get i) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map xs g).symm
  change (xs.map g).sum / xs.length = _
  rw [hm,Fintype.expect_eq_sum_div_card,← line_denominator S true]
  apply congrArg (· / (xs.length : ℝ))
  exact Fintype.sum_equiv (lineEquiv S true) _ _ (fun i => congrArg g (hline i))

theorem partial_expect (f : Draw → ℝ) :
    ((partialNames (pointLabels (n,false))).map fun j =>
      value j.2 * ((pointLabels (n,true)).map fun v => f (1,j.1,v)).sum /
        (pointLabels (n,true)).length / 3).sum =
      (𝔼 j : Pt F a, 𝔼 w : Pt F d, f (expose S (.inr (.inl (j,w))))) / 3 := by
  simp only [partialNames_exact,List.map_map,Function.comp_def,value,Nat.cast_one]
  have h (j : ℕ) : (1:ℝ) / (pointLabels (n,false)).length *
      ((pointLabels (n,true)).map fun v => f (1,j,v)).sum /
        (pointLabels (n,true)).length / 3 =
      (1 / (pointLabels (n,false)).length / 3) * (𝔼 w : Pt F d, f (1,j,radix S w)) := by
    unfold radix
    rw [← point_mean S true (fun v => f (1,j,v))]
    ring
  simp only [h,List.sum_map_mul_left]
  have pp : ((pointLabels (n,false)).map (fun j => 𝔼 w : Pt F d, f (1,j,radix S w))).sum /
        (pointLabels (n,false)).length = (𝔼 j : Pt F a, 𝔼 w : Pt F d, f (1,radix S j,radix S w)) :=
    point_mean S false _
  simp only [expose]
  rw [← pp]
  ring

theorem link_expect (f : Draw → ℝ) (μs : Fin n → HaltingLCS.NativeRootMassArithmetic.Fraction)
    (μ : PMF (Fin n)) (hμ : ∀ i, value (μs i) = (μ i).toReal) :
    ((weightedNames (List.ofFn μs)).map fun j =>
      value j.2 * ((pointLabels (n,true)).map fun v => f (2,j.1,v)).sum /
        (pointLabels (n,true)).length / 3).sum =
      bitRealExpect μ (fun j => 𝔼 w : Pt F d, f (expose S (.inr (.inr (j,w))))) / 3 := by
  rw [weightedNames_exact,List.map_ofFn,List.sum_ofFn]
  unfold bitRealExpect
  simp only [Function.comp_def,hμ,expose]
  have h (i : Fin n) :
      (μ i).toReal * ((pointLabels (n,true)).map fun v => f (2,i.val,v)).sum /
        (pointLabels (n,true)).length / 3 =
      (μ i).toReal * (𝔼 w : Pt F d, f (2,i.val,radix S w)) / 3 := by
    unfold radix
    rw [← point_mean S true (fun v => f (2,i.val,v))]
    ring
  simp only [h,Finset.sum_div]

theorem realLaw (f : Draw → ℝ) (μs : Fin n → HaltingLCS.NativeRootMassArithmetic.Fraction)
    (μ : PMF (Fin n)) (hμ : ∀ i, value (μs i) = (μ i).toReal) :
    expect (draws (n,List.ofFn μs)) f =
      bitRealExpect (HaltingLCSKernelSampler.law (show 1 ≤ d by simp [dimension]) μ : PMF R)
        (f ∘ expose S) := by
  rw [NativeKernelRealDrawLaw.full,law_exact]
  dsimp only
  rw [line_expect S f (line_index_exact S true),partial_expect S f,link_expect S f _ μ hμ]
  simp only [Function.comp_apply]
  ring

end
end HaltingLCS.NativeKernelDrawFaithful

#print axioms HaltingLCS.NativeKernelDrawFaithful.expose_injective
#print axioms HaltingLCS.NativeKernelDrawFaithful.realLaw
