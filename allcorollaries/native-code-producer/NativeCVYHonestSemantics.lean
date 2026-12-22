import NativeCVYHonestGridModel
import NativeCVYTestExposure

/-! Pure native honest semantics in canonical affine directions. This
perfectness argument does not depend on proving the executable point
lookups. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeCVYHonestConcrete

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYGeometryExact
open HaltingLCS.NativeCVYLines (manuscriptFieldBits manuscriptDim)
open HaltingLCS.NativeCVYDenseLocations HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYTestExposure
open HaltingLCS.NativeCVYHonestAnswers HaltingLCS.NativeCVYHonestState
open HaltingLCS.NativeBinarySelection (rowVec)
open HaltingLCS.NativeKernelPaddedInterpolation (Word)
open scoped BigOperators

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
variable {n : ℕ} (S : Selected n)
local notation "M" => S.modulus
local notation "F₀" => K M
local notation "e₀" => manuscriptFieldBits n
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "w" => wire M

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = e₀) := ⟨S.degree⟩

abbrev OQ := OuterQuestion F₀ n m₀
abbrev AQ := AliceQuestion F₀ n m₀ s₀
abbrev BQ := BobFieldQuestion F₀ n m₀ s₀

def outerStart : OQ S → Point F₀ m₀
  | .inl l => CanonicalVerifierLines.base (label M) l
  | .inr (i,_) => concreteLocations M i

def outerSlope : OQ S → Point F₀ m₀
  | .inl l => CanonicalVerifierLines.step (label M) l
  | .inr (_,v) => v

def outerPoly (bits : Word) (j : OQ S) : Polynomial F₀ :=
  restrictLine (gridPolynomial S bits) (outerStart S j) (outerSlope S j)

def innerPoly (bits : Word) (j : OQ S) : MvPolynomial (Fin s₀) F₀ :=
  binaryLift s₀ (outerPoly S bits j)

def localFrame : AQ S → Point F₀ s₀ × Point F₀ s₀
  | .inl (_,l) => (CanonicalVerifierLines.base (label M) l,CanonicalVerifierLines.step (label M) l)
  | .inr (_,t,z) => (momentPoint s₀ t,z)

def outerKey : AQ S → OQ S
  | .inl (j,_) => j
  | .inr (j,_,_) => j

def mathematicalAlice (bits : Word) (a : AQ S) : Coefficients F₀ s₀ :=
  lineCoefficientMap s₀ (localFrame S a).1 (localFrame S a).2 (innerPoly S bits (outerKey S a))

def mathematicalBob (bits : Word) : BQ S → F₀
  | .inl (j,z) => MvPolynomial.eval z (innerPoly S bits j)
  | .inr x => MvPolynomial.eval x (gridPolynomial S bits)

/-- Linear forms for the exact native-coordinate chart. In the joint
presentation they are composed with the ambient V2 evaluation map. -/
def gridLinear : (Fin n → ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin m₀) F₀ :=
  bitGridInterpolation (firstLabels M (grid_room M)) (concreteGridLabels n)

def innerLinear (j : OQ S) : (Fin n → ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin s₀) F₀ :=
  ((binaryLineLift (bitOuterDegree n) (outerStart S j) (outerSlope S j)).restrictScalars
    (ZMod 2)).comp (gridLinear S)

def aliceLinear (a : AQ S) : (Fin n → ZMod 2) →ₗ[ZMod 2] Coefficients F₀ s₀ :=
  ((lineCoefficientMap s₀ (localFrame S a).1 (localFrame S a).2).restrictScalars
    (ZMod 2)).comp (innerLinear S (outerKey S a))

def bobLinear : BQ S → (Fin n → ZMod 2) →ₗ[ZMod 2] F₀
  | .inl (j,z) =>
    (((MvPolynomial.aeval z).toLinearMap).restrictScalars (ZMod 2)).comp (innerLinear S j)
  | .inr x =>
    (((MvPolynomial.aeval x).toLinearMap).restrictScalars (ZMod 2)).comp (gridLinear S)

theorem aliceLinear_eval (bits : Word) (a : AQ S) :
    aliceLinear S a (rowVec n bits) = mathematicalAlice S bits a := rfl

theorem bobLinear_eval (bits : Word) (b : BQ S) :
    bobLinear S b (rowVec n bits) = mathematicalBob S bits b := by
  cases b <;> rfl

private theorem evalMathematicalAlice (bits : Word) (a : AQ S) (t : F₀) :
    coefficientEval s₀ t (mathematicalAlice S bits a) =
      MvPolynomial.eval ((localFrame S a).1 + t • (localFrame S a).2)
        (innerPoly S bits (outerKey S a)) :=
  lineCoefficientMap_eval (binaryLift_totalDegree_le s₀ _) _ _ t

private theorem evalMomentInner (bits : Word) (j : OQ S) (t : F₀) :
    MvPolynomial.eval (momentPoint s₀ t) (innerPoly S bits j) =
      MvPolynomial.eval (outerStart S j + t • outerSlope S j) (gridPolynomial S bits) := by
  change MvPolynomial.eval (fun i : Fin s₀ => t ^ 2 ^ i.val)
    (binaryLineLift (bitOuterDegree n) (outerStart S j) (outerSlope S j) (gridPolynomial S bits)) = _
  exact eval_binaryLineLift (outerStart S j) (outerSlope S j) (gridPolynomial S bits)
    (bitGridInterpolation_degree _ _ _) t

private theorem direct_eval (bits : Word) (j : OQ S) (t : F₀) (z : Point F₀ s₀) :
    coefficientEval s₀ 0 (mathematicalAlice S bits (.inr (j,t,z))) =
      MvPolynomial.eval (outerStart S j + t • outerSlope S j) (gridPolynomial S bits) := by
  rw [evalMathematicalAlice]
  change MvPolynomial.eval (momentPoint s₀ t + 0 • z) (innerPoly S bits j) = _
  rw [zero_smul,add_zero,evalMomentInner S bits j t]

/-- The encoded native answers above match one honest semantic answer
family that wins every actual draw, using native affine coordinates on
both layers rather than equating those coordinates with an arbitrary
classical choice of line parameter. -/
theorem mathematical_accepts (bits : Word) (lambda : F₀ →ₗ[ZMod 2] ZMod 2)
    (hfun : lambda 1 = 1) (d : BitDraw F₀ n m₀ s₀) :
    bitAccepts lambda (mathematicalAlice S bits) (mathematicalBob S bits) (rowVec n bits)
      (nativeTest M (concreteLocations M) d) := by
  rcases d with ⟨j,l,u⟩ | ⟨⟨j,t,z⟩,opt⟩
  · exact evalMathematicalAlice S bits (.inl (j,l)) u
  · cases opt with
    | some u => exact evalMathematicalAlice S bits (.inr (j,t,z)) u.val
    | none =>
      rcases j with l | ⟨i,v⟩
      · exact direct_eval S bits (.inl l) t z
      · by_cases ht : t = 0
        · subst t
          simp only [nativeTest,ite_true,bitAccepts]
          rw [direct_eval S bits (.inr (i,v)) 0 z]
          change lambda (MvPolynomial.eval (outerStart S (.inr (i,v)) + (0 : F₀) •
            outerSlope S (.inr (i,v))) (gridPolynomial S bits)) = rowVec n bits i
          rw [zero_smul,add_zero]
          change lambda (MvPolynomial.eval
            (gridPoint (firstLabels M (grid_room M)) (concreteGridLabels n i))
              (bitGridInterpolation (firstLabels M (grid_room M))
                (concreteGridLabels n) (rowVec n bits))) = rowVec n bits i
          rw [eval_bitGridInterpolation_at (firstLabels M (grid_room M)).injective
            (concreteGridLabels n).injective]
          exact lambda_fieldBit lambda hfun _
        · simp only [nativeTest,ite_eq_right ht,bitAccepts]
          change coefficientEval s₀ 0 (mathematicalAlice S bits (.inr (.inr (i,v),t,z))) =
            MvPolynomial.eval (outerStart S (.inr (i,v)) + t • outerSlope S (.inr (i,v)))
              (gridPolynomial S bits)
          exact direct_eval S bits (.inr (i,v)) t z

end
end HaltingLCS.NativeCVYHonestConcrete

#print axioms HaltingLCS.NativeCVYHonestConcrete.mathematical_accepts
#print axioms HaltingLCS.NativeCVYHonestConcrete.aliceLinear_eval
#print axioms HaltingLCS.NativeCVYHonestConcrete.bobLinear_eval
