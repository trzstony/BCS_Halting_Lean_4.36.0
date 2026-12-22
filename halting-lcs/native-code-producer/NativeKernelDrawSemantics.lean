import NativeKernelDrawLaw
import NativeConcreteViewLaw

/-! Uniform point enumeration in the native radix order and its
measure-theoretic bridge. This bridges a concrete list mean to the
reference finite test's expectation without requiring the mathlib
field's arbitrary enumeration to be executable. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 630000
namespace HaltingLCS.NativeKernelDrawSemantics

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open HaltingLCS.NativeKernelDraws HaltingLCS.NativeConcreteKernel
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernelSetup
open ProjectionPCPFieldBitNativeCodec Polynomial
open HaltingLCS.NativeKernelResources (profile profile_exact)
open HaltingLCS.NativeCVYLines (ordinaryLines canonicalPair ordinaryLineEquiv ordinaryLines_mem)
open scoped BigOperators

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

theorem range_sum {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [show (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp, List.sum_ofFn]

theorem range_mean {A : Type} [Fintype A] {s : ℕ} (e : A ≃ Fin s) (f : ℕ → ℝ) :
    ((List.range s).map f).sum / s = 𝔼 i : A, f (e i).val := by
  rw [range_sum, Fintype.expect_eq_sum_div_card,
    Fintype.card_congr e, Fintype.card_fin]
  exact congrArg (· / (s : ℝ)) (Fintype.sum_equiv e.symm _ _ (fun x => by simp))

variable {n : ℕ} (S : Selected n)
local notation "k" => fieldWidth (kernelTarget n)
local notation "M" => S.modulus
local notation "F" => K M
local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = k) := ⟨S.degree⟩

def dimension (b : Bool) := kernelM n + kernelM n + if b then 1 else 0

theorem point_mean (b : Bool) (f : ℕ → ℝ) :
    ((pointLabels (n,b)).map f).sum / (pointLabels (n,b)).length =
      𝔼 i : Fin (dimension (n := n) b) → F, f (CanonicalVerifierLines.pointLabel (label M) i).val := by
  rw [pointLabels_exact, profile_exact _ S]
  simp only [List.length_range, pow_mul]
  exact range_mean (CanonicalVerifierLines.pointLabel (label M)) f

theorem lead : S.modulus.get (Fin.last k) = 1 := by
  have hh := Polynomial.Monic.coeff_natDegree S.monic
  rw [S.degree, polynomialFromWire_coeff, wireCoeff, dite_eq_left (Nat.lt_succ_self _)] at hh
  exact hh

def rawProfile (b : Bool) : NativeCVYLines.Profile :=
  ((NativeKernelResources.budget n,k,dimension (n := n) b),residueBoolWord M)

theorem rawProfile_exact (b : Bool) : profile (n,b) = rawProfile S b := by
  rw [profile_exact (n,b) S]
  cases b <;> rfl

include S in
private theorem rawS (b : Bool) :
    2 ^ k ≤ nativeLayoutFieldBudget (NativeKernelResources.budget n) := by
  have h₁ := NativeKernelResources.scalar_admits_native (n,b)
  rwa [rawProfile_exact S b] at h₁

include S in
private theorem rawA (b : Bool) :
    2 ^ (k*dimension (n := n) b) ≤ nativeLayoutFieldBudget (NativeKernelResources.budget n) := by
  have h₂ := NativeKernelResources.profile_admits_native (n,b)
  rwa [rawProfile_exact S b] at h₂

def rawLineEquiv (b : Bool) :
    Fin (ordinaryLines (rawProfile S b)).length ≃ LocalVerifierSampler.Line F (dimension (n := n) b) :=
  ordinaryLineEquiv M S.monic S.degree (NativeKernelResources.budget n) (lead S) (rawS S b) (rawA S b)

def lineEquiv (b : Bool) :
    Fin (ordinaryLines (profile (n,b))).length ≃ LocalVerifierSampler.Line F (dimension (n := n) b) :=
  (finCongr (congrArg (fun p => (ordinaryLines p).length) (rawProfile_exact S b))).trans (rawLineEquiv S b)

private theorem rawLineIndex (b : Bool) (i : Fin (ordinaryLines (rawProfile S b)).length) :
    (ordinaryLines (rawProfile S b)).get i =
      canonicalPair M S.monic S.degree (rawLineEquiv S b i) := by
  let L := ordinaryLines (rawProfile S b)
  let f := fun l : LocalVerifierSampler.Line F (dimension (n := n) b) =>
    (⟨canonicalPair M S.monic S.degree l,
      (ordinaryLines_mem M S.monic S.degree (NativeKernelResources.budget n) (lead S) (rawS S b)
        (rawA S b) _).mpr ⟨l,rfl⟩⟩ : {c // c ∈ L})
  let E := (List.Nodup.getEquiv L (NativeCVYLines.ordinaryLines_nodup _))
  have h₀ : Function.Bijective f := by
    constructor
    · intro l l' e
      apply ProjectionPCPFieldBitLinePacking.lineCode_injective (label M)
      exact Prod.ext (Fin.ext (congrArg (fun a : {c // c ∈ L} => a.val.1) e))
        (Fin.ext (congrArg (fun a : {c // c ∈ L} => a.val.2) e))
    · intro c
      obtain ⟨l,hl⟩ := (ordinaryLines_mem M S.monic S.degree (NativeKernelResources.budget n)
        (lead S) (rawS S b) (rawA S b) c.val).mp c.property
      exact ⟨l,Subtype.ext hl⟩
  change (E i).val = (f ((Equiv.ofBijective f h₀).symm (E i))).val
  exact congrArg Subtype.val ((Equiv.ofBijective f h₀).apply_symm_apply (E i)).symm

theorem line_index_exact (b : Bool) (i : Fin (ordinaryLines (profile (n,b))).length) :
    (ordinaryLines (profile (n,b))).get i = canonicalPair M S.monic S.degree (lineEquiv S b i) := by
  let h := congrArg (fun p => (ordinaryLines p).length) (rawProfile_exact S b)
  have he : (ordinaryLines (profile (n,b))).get i =
      (ordinaryLines (rawProfile S b)).get (finCongr h i) := by
    have hg (p q : List NativeCVYLines.PairCode) (e : p = q) (j : Fin p.length) :
        p.get j = q.get (finCongr (congrArg List.length e) j) := by
      subst q
      rfl
    exact hg _ _ (congrArg ordinaryLines (rawProfile_exact S b)) i
  rw [he]
  exact rawLineIndex S b (finCongr h i)

theorem line_denominator (b : Bool) :
    (ordinaryLines (profile (n,b))).length = Fintype.card (LocalVerifierSampler.Line F (dimension (n := n) b)) := by
  simpa using Fintype.card_congr (lineEquiv S b)

end
end HaltingLCS.NativeKernelDrawSemantics

#print axioms HaltingLCS.NativeKernelDrawSemantics.point_mean
#print axioms HaltingLCS.NativeKernelDrawSemantics.line_denominator

#print axioms HaltingLCS.NativeKernelDrawSemantics.line_index_exact
