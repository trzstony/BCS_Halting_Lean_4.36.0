module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseFourier
public import Papers.LowTotalDegree.BCSHalting.CVYBaseWords
public import Papers.LowTotalDegree.BCSHalting.CVYBitPerfect
import Mathlib.Tactic

/-! The initial generator vectors and parity relators obtained from
the exact checked CVY bit sampler, including the comparison masks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset
open CVY (BitField Coefficients)
open scoped BigOperators

section Dual

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def maskFunctional (w : Bits I) : Bits I →ₗ[Bit] Bit where
  toFun a := a ⬝ᵥ w
  map_add' a b := add_dotProduct a b w
  map_smul' b a := smul_dotProduct b a w

def functionalMask (L : Bits I →ₗ[Bit] Bit) : Bits I := fun i => L (Pi.single i 1)

theorem functionalMask_pair (L : Bits I →ₗ[Bit] Bit) (a : Bits I) :
    a ⬝ᵥ functionalMask L = L a := by
  calc
    _ = L (∑ i, (a i) • Pi.single i 1) := by
      simp only [dotProduct, functionalMask, map_sum, map_smul, smul_eq_mul]
    _ = _ := congrArg L (pi_eq_sum_univ' a).symm

def pulledMask (L : Bits I →ₗ[Bit] Bits J) (w : Bits J) : Bits I :=
  functionalMask ((maskFunctional w).comp L)

theorem pulledMask_pair (L : Bits I →ₗ[Bit] Bits J) (w : Bits J) (a : Bits I) :
    a ⬝ᵥ pulledMask L w = L a ⬝ᵥ w :=
  functionalMask_pair _ _

omit [Fintype I] in
theorem pulledMask_add (L : Bits I →ₗ[Bit] Bits J) (v w : Bits J) :
    pulledMask L (v + w) = pulledMask L v + pulledMask L w := by
  funext i
  exact dotProduct_add (L (Pi.single i 1)) v w

omit [Fintype I] in
theorem pulledMask_zero (L : Bits I →ₗ[Bit] Bits J) : pulledMask L 0 = 0 := by
  funext i
  exact dotProduct_zero _

omit [Fintype I] in
theorem pulledMask_comp {K : Type} [Fintype K] [DecidableEq J]
    (L : Bits I →ₗ[Bit] Bits J) (R : Bits J →ₗ[Bit] Bits K) (w : Bits K) :
    pulledMask (R.comp L) w = pulledMask L (pulledMask R w) := by
  funext i
  exact (pulledMask_pair R w (L (Pi.single i 1))).symm

end Dual

section Coordinates

variable {F : Type} [Field F] [Algebra Bit F] [Fintype F]

abbrev FieldWidth (F : Type) [Field F] [Algebra Bit F] := Fin (Module.finrank Bit F)

def fieldCoordinates : F ≃ₗ[Bit] Bits (FieldWidth F) := (Module.finBasis Bit F).equivFun

def coeffCoordinates (s : ℕ) :
    Coefficients F s ≃ₗ[Bit] Bits (Fin (s + 1) × FieldWidth F) :=
  (LinearEquiv.piCongrRight fun _ => fieldCoordinates).trans (LinearEquiv.curry Bit Bit _ _).symm

def bitCoordinates : Bit ≃ₗ[Bit] Bits Unit where
  toFun b _ := b
  invFun a := a ()
  left_inv b := rfl
  right_inv a := funext fun u => by cases u; rfl
  map_add' x y := rfl
  map_smul' x y := rfl

end Coordinates

section Concrete

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

local notation "F₀" => BitField 3200 k
local notation "M₀" => CVY.bitOuterDim k
local notation "S₀" => CVY.bitInnerDim k


abbrev AliceIndex := Fin (S₀ + 1) × FieldWidth F₀
abbrev BobFieldIndex := FieldWidth F₀

def linearAlice (a : CVY.AliceQuestion F₀ k M₀ S₀) : Binary k →ₗ[Bit] Bits (AliceIndex k) :=
  (coeffCoordinates S₀).toLinearMap.comp (CVY.concreteBitAlice 3200 k a)

def linearBobField (b : CVY.BobFieldQuestion F₀ k M₀ S₀) :
    Binary k →ₗ[Bit] Bits (BobFieldIndex k) :=
  fieldCoordinates.toLinearMap.comp (CVY.concreteBitBob 3200 k b)

def linearBobBit (i : Fin k) : Binary k →ₗ[Bit] Bits Unit :=
  bitCoordinates.toLinearMap.comp (LinearMap.proj i)

def linearScalarRead (t : F₀) : Bits (AliceIndex k) →ₗ[Bit] Bits (BobFieldIndex k) :=
  fieldCoordinates.toLinearMap.comp ((CVY.scalarRead S₀ t).comp
    (coeffCoordinates S₀).symm.toLinearMap)

def linearBitRead : Bits (AliceIndex k) →ₗ[Bit] Bits Unit :=
  bitCoordinates.toLinearMap.comp ((CVY.bitRead S₀ (CVY.concreteBitFunctional 3200 k)).comp
    (coeffCoordinates S₀).symm.toLinearMap)

theorem linearScalarRead_perfect (hk : 0 < k) (a : CVY.AliceQuestion F₀ k M₀ S₀)
    (b : CVY.BobFieldQuestion F₀ k M₀ S₀) (t : F₀)
    (h : Sum.inl (a, b, t) ∈ (CVY.concreteBitTestLaw 3200 k hk).support) :
    (linearScalarRead k t).comp (linearAlice k a) = linearBobField k b := by
  apply LinearMap.ext
  intro x
  change fieldCoordinates
    (CVY.scalarRead S₀ t ((coeffCoordinates S₀).symm
      (coeffCoordinates S₀ (CVY.concreteBitAlice 3200 k a x)))) =
    fieldCoordinates (CVY.concreteBitBob 3200 k b x)
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg fieldCoordinates (CVY.concreteBit_perfect 3200 k hk x (.inl (a, b, t)) h)

theorem linearBitRead_perfect (hk : 0 < k) (a : CVY.AliceQuestion F₀ k M₀ S₀) (i : Fin k)
    (h : Sum.inr (a, i) ∈ (CVY.concreteBitTestLaw 3200 k hk).support) :
    (linearBitRead k).comp (linearAlice k a) = linearBobBit k i := by
  apply LinearMap.ext
  intro x
  change bitCoordinates
    (CVY.bitRead S₀ (CVY.concreteBitFunctional 3200 k) ((coeffCoordinates S₀).symm
      (coeffCoordinates S₀ (CVY.concreteBitAlice 3200 k a x)))) = bitCoordinates (x i)
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg bitCoordinates (CVY.concreteBit_perfect 3200 k hk x (.inr (a, i)) h)

omit [Fintype F₀] [DecidableEq F₀] in
theorem linearBobBit_mask (i : Fin k) :
    pulledMask (linearBobBit k i) (fun _ => 1) = standard i := by
  classical
  funext j
  change (∑ _ : Unit, (Pi.single j (1 : Bit) : Binary k) i * 1) = _
  rw [Fintype.sum_unique, mul_one]
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same, standard_apply_same]
  · rw [Pi.single_eq_of_ne h, standard_apply_other (Ne.symm h)]

def actualParityWord {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] (f : Binary k →ₗ[Bit] Bits I) (g : Binary k →ₗ[Bit] Bits J)
    (L : Bits I →ₗ[Bit] Bits W) (R : Bits J →ₗ[Bit] Bits W)
    (w : Bits W) (t : Bits I) (u : Bits J) : BaseWord k :=
  parityWord (pulledMask f t) (pulledMask f (t + pulledMask L w))
    (pulledMask g u) (pulledMask g (u + pulledMask R w))

omit [Fintype F₀] [DecidableEq F₀] in
theorem actualParityWord_rel {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] (f : Binary k →ₗ[Bit] Bits I) (g : Binary k →ₗ[Bit] Bits J)
    (L : Bits I →ₗ[Bit] Bits W) (R : Bits J →ₗ[Bit] Bits W) (h : L.comp f = R.comp g)
    (w : Bits W) (t : Bits I) (u : Bits J) :
    CVYFullWordWalk.eval (label k) (actualParityWord k f g L R w t u) = 1 := by
  apply parityWord_trivial
  rw [pulledMask_add, pulledMask_add, ← add_assoc, ← add_assoc, vector_add_self, vector_add_self,
    zero_add, zero_add, ← pulledMask_comp, ← pulledMask_comp, h]

end Concrete

end Papers.LowTotalDegree.BCSHalting.CVYBase
