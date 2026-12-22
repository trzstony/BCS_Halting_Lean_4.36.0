import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparisonSoundness
import Mathlib.Tactic

/-! The actual field/chart/linear-legal-view instance of the §3 comparison
and Fourier law. No field isomorphism with the previous chosen field,
and no equality of presentation laws, is used or needed. -/
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open BCSHalting.CVY BCSHalting.CVY.Weighted
open BCSHalting.CVYBase (Bits Binary pulledMask hsSq maxDensity maxDensity_psd fourierPOVM
  bitCoordinates)
open BCSHalting.HaltingLCSCodeView
open BCSHalting.HaltingLCSCodeRelations (namedAssignment namedComparisonWord
  namedComparisonWord_length namedComparison_defect_exact fourierBit designatedMean_bound codeConstant prescribedCode)
open Matrix Cslib.Quantum StrategyMatrix
open BCSHalting.CVYFullWordWalk (eval)
open MixedBlock (prob)
open RecoveryDistance (prob_map)
open scoped BigOperators ComplexOrder

noncomputable section

variable {F R : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {k m s : ℕ} {V : Views k R}

structure Chart (F : Type) [Field F] [Algebra Bit F] (s : ℕ) (V : Views k R) where
  fieldWidth : ℕ
  coeffWidth : ℕ
  legalWidth : R → ℕ
  field : F ≃ₗ[Bit] Bits (Fin fieldWidth)
  coeff : Coefficients F s ≃ₗ[Bit] Bits (Fin coeffWidth)
  legal : (r : R) → V.legal r ≃ₗ[Bit] Bits (Fin (legalWidth r))
  lambda : F →ₗ[Bit] Bit

variable (C : Chart F s V)

abbrev AQuestion (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k m s : ℕ) (R : Type) := AliceQuestion F k m s ⊕ R

def IxA : AQuestion F k m s R → Type
  | .inl _ => Fin C.coeffWidth
  | .inr r => Fin (C.legalWidth r)

def IxB : BobQuestion F k m s → Type
  | .inl _ => Fin C.fieldWidth
  | .inr _ => Unit

def IxW : CombinedTest V F m s → Type
  | .inl (.inl _) => Fin C.fieldWidth
  | .inl (.inr _) => Unit
  | .inr _ => Unit

instance (a : AQuestion F k m s R) : Fintype (IxA C a) := by
  cases a <;> unfold IxA <;> infer_instance
instance (a : AQuestion F k m s R) : DecidableEq (IxA C a) := by
  cases a <;> unfold IxA <;> infer_instance
instance (b : BobQuestion F k m s) : Fintype (IxB C b) := by
  cases b <;> unfold IxB <;> infer_instance
instance (b : BobQuestion F k m s) : DecidableEq (IxB C b) := by
  cases b <;> unfold IxB <;> infer_instance
instance (t : CombinedTest V F m s) : Fintype (IxW C t) := by
  rcases t with (_ | _) | _ <;> unfold IxW <;> infer_instance
instance (t : CombinedTest V F m s) : DecidableEq (IxW C t) := by
  rcases t with (_ | _) | _ <;> unfold IxW <;> infer_instance

def leftCompare : (t : CombinedTest V F m s) →
    Bits (IxA C (combinedAlice V t)) →ₗ[Bit] Bits (IxW C t)
  | .inl (.inl (_, _, u)) =>
    C.field.toLinearMap.comp ((scalarRead s u).comp C.coeff.symm.toLinearMap)
  | .inl (.inr _) =>
    bitCoordinates.toLinearMap.comp ((bitRead s C.lambda).comp C.coeff.symm.toLinearMap)
  | .inr ⟨r, j⟩ =>
    bitCoordinates.toLinearMap.comp ((LinearMap.proj j).comp
      ((V.legal r).subtype.comp (C.legal r).symm.toLinearMap))

def rightCompare : (t : CombinedTest V F m s) →
    Bits (IxB C (combinedBob V t)) →ₗ[Bit] Bits (IxW C t)
  | .inl (.inl _) => LinearMap.id
  | .inl (.inr _) => LinearMap.id
  | .inr _ => LinearMap.id

abbrev LeftName (m : ℕ) := Σ a : AQuestion F k m s R, {p : Bits (IxA C a) // p ≠ 0}
abbrev RightName (m : ℕ) := Σ b : BobQuestion F k m s, {p : Bits (IxB C b) // p ≠ 0}
abbrev Named (m : ℕ) := LeftName C m ⊕ RightName C m

def leftTag (a : AQuestion F k m s R) (p : {p : Bits (IxA C a) // p ≠ 0}) :
    Named C m := .inl ⟨a, p⟩
def rightTag (b : BobQuestion F k m s) (p : {p : Bits (IxB C b) // p ≠ 0}) :
    Named C m := .inr ⟨b, p⟩

def bitTag (m : ℕ) (i : Fin k) : Named C m :=
  rightTag C (.inr i) ⟨fun _ => 1, by intro h; exact one_ne_zero (congrFun h ())⟩

abbrev FourierDraw (m : ℕ) := Σ t : CombinedTest V F m s,
  Bits (IxW C t) × Bits (IxA C (combinedAlice V t)) × Bits (IxB C (combinedBob V t))

def fourierWord : FourierDraw C m → CVYFullWordWalk.Word (Named C m)
  | ⟨t, w, a, b⟩ =>
    namedComparisonWord (leftTag C (combinedAlice V t)) (rightTag C (combinedBob V t))
      (pulledMask (leftCompare C t) w) a (pulledMask (rightCompare C t) w) b

theorem fourierWord_length (d : FourierDraw C m) : (fourierWord C d).length ≤ 4 := by
  rcases d with ⟨t, w, a, b⟩
  exact namedComparisonWord_length _ _ _ _ _ _

def fourierDrawLaw (δ : PMF (CombinedTest V F m s)) : PMF (FourierDraw C m) :=
  δ.bind fun t =>
    (bitUniform (Bits (IxW C t))).bind fun w =>
      (bitUniform (Bits (IxA C (combinedAlice V t)))).bind fun a =>
        (bitUniform (Bits (IxB C (combinedBob V t)))).map fun b => ⟨t, w, a, b⟩

def fourierLaw (δ : PMF (CombinedTest V F m s)) : PMF (CVYFullWordWalk.Word (Named C m)) :=
  (fourierDrawLaw C δ).map (fourierWord C)

section FiniteLaws
variable [Fintype R]

instance (t : CombinedTest V F m s) : Fintype
    (Bits (IxW C t) × Bits (IxA C (combinedAlice V t)) × Bits (IxB C (combinedBob V t))) :=
  inferInstance

instance : Fintype (FourierDraw C m) := by
  change Fintype (Σ t : CombinedTest V F m s,
    Bits (IxW C t) × Bits (IxA C (combinedAlice V t)) × Bits (IxB C (combinedBob V t)))
  exact Sigma.instFintype

instance : Fintype (Named C m) := by
  classical
  exact inferInstanceAs (Fintype (LeftName C m ⊕ RightName C m))

theorem fourierDrawLaw_exact (δ : PMF (CombinedTest V F m s)) (f : FourierDraw C m → ℝ) :
    bitRealExpect (fourierDrawLaw C δ) f =
      bitRealExpect δ (fun t => 𝔼 w : Bits (IxW C t), 𝔼 a : Bits (IxA C (combinedAlice V t)),
        𝔼 b : Bits (IxB C (combinedBob V t)), f ⟨t, w, a, b⟩) := by
  simp [fourierDrawLaw, bitRealExpect_bind, bitRealExpect_map, bitRealExpect_uniform,
    Function.comp_apply]

end FiniteLaws

variable {D : Type} [Fintype D] [DecidableEq D]

local notation "M" => Matrix D D ℂ
local notation "ρ" => maxDensity D

def aPOVM (U : Named C m → unitary M) (a : AQuestion F k m s R) : POVM (Bits (IxA C a)) D :=
  transposePOVM (fourierPOVM (namedAssignment U (leftTag C a)))

def bPOVM (U : Named C m → unitary M) (b : BobQuestion F k m s) : POVM (Bits (IxB C b)) D :=
  fourierPOVM (namedAssignment U (rightTag C b))

def gameA (U : Named C m → unitary M) (a : AliceQuestion F k m s) : POVM (Coefficients F s) D :=
  mapOutcome C.coeff.symm (aPOVM C U (.inl a))

def gameB (U : Named C m → unitary M) (b : BobFieldQuestion F k m s) : POVM F D :=
  mapOutcome C.field.symm (bPOVM C U (.inl b))

def gameBit (U : Named C m → unitary M) (i : Fin k) : POVM Bit D :=
  fourierBit (namedAssignment U (rightTag C (.inr i)))

def gameView (U : Named C m → unitary M) (r : R) : POVM (Word (V.width r)) D :=
  mapOutcome (fun a => ((C.legal r).symm a).val) (aPOVM C U (.inr r))

theorem gameView_legal (U : Named C m → unitary M) (r : R)
    (a : Word (V.width r)) (ha : a ∉ V.legal r) : (gameView C U r).effect a = 0 := by
  apply mapOutcome_effect_zero
  intro x h
  exact ha (h ▸ ((C.legal r).symm x).property)

def fourierReject (U : Named C m → unitary M) (t : CombinedTest V F m s) : ℝ :=
  prob ρ (aPOVM C U (combinedAlice V t)) (bPOVM C U (combinedBob V t))
    (fun a b => leftCompare C t a ≠ rightCompare C t b)

theorem fourierReject_eq (U : Named C m → unitary M) (t : CombinedTest V F m s) :
    fourierReject C U t =
      combinedReject V C.lambda (gameA C U) (gameB C U)
        (gameBit C U) (gameView C U) t := by
  classical
  rcases t with ⟨⟨a, b, t⟩ | ⟨a, i⟩⟩ | ⟨r, j⟩
  · change _ = prob ρ (gameA C U a) (gameB C U b) (fun c y => coefficientEval s t c ≠ y)
    rw [gameA, gameB]
    erw [prob_map maxDensity_psd]
    unfold fourierReject
    apply congrArg (prob ρ _ _)
    funext x y
    apply propext
    change C.field (coefficientEval s t (C.coeff.symm x)) ≠ y ↔ _
    rw [← C.field.apply_symm_apply y]
    simp only [LinearEquiv.symm_apply_apply]
    exact C.field.injective.ne_iff
  · change _ = prob ρ (gameA C U a) (gameBit C U i)
      (fun c y => C.lambda (coefficientEval s 0 c) ≠ y)
    rw [gameA, gameBit, fourierBit]
    erw [prob_map maxDensity_psd]
    unfold fourierReject
    apply congrArg (prob ρ _ _)
    funext x y
    apply propext
    change bitCoordinates (C.lambda (coefficientEval s 0 (C.coeff.symm x))) ≠ y ↔ _
    exact ⟨fun h he => h (funext fun u => by cases u; exact he), fun h he => h (congrFun he ())⟩
  · change _ = prob ρ (gameView C U r) (gameBit C U (V.index r j)) (fun a b => a j ≠ b)
    rw [gameView, gameBit, fourierBit]
    erw [prob_map maxDensity_psd]
    unfold fourierReject
    apply congrArg (prob ρ _ _)
    funext x y
    apply propext
    change bitCoordinates (((C.legal r).symm x).val j) ≠ y ↔ _
    exact ⟨fun h he => h (funext fun u => by cases u; exact he), fun h he => h (congrFun he ())⟩

def drawDefect (U : Named C m → unitary M) (d : FourierDraw C m) : ℝ :=
  hsSq ((eval U (fourierWord C d)).val - 1)

variable [Fintype R] [Nonempty D]

theorem fourier_mean_defect (U : Named C m → unitary M) (δ : PMF (CombinedTest V F m s)) :
    bitRealExpect (fourierDrawLaw C δ) (drawDefect C U) =
      2 * bitRealExpect δ (combinedReject V C.lambda (gameA C U)
        (gameB C U) (gameBit C U) (gameView C U)) := by
  rw [fourierDrawLaw_exact, ← realExpect_const_mul]
  apply congrArg (bitRealExpect δ)
  funext t
  rw [← fourierReject_eq]
  exact namedComparison_defect_exact U (leftTag C (combinedAlice V t))
    (rightTag C (combinedBob V t)) (leftCompare C t) (rightCompare C t)

theorem fourier_stability (U : Named C m → unitary M) {n l b : ℕ}
    (v : Fin l → Binary n) (p : PMF R) (input : Fin l → Fin k) (μ : PMF (Fin l))
    {K : ℝ} (hK : 0 ≤ K) (hrob : Robust V p (prescribedCode v) μ input K)
    (hm : 0 < m) (hs : 0 < s) (hb : s * 2 ^ (s - 1) ≤ b)
    (hqs : 3200 * (s + 1) ≤ Fintype.card F ∨ 8 * (s + 1) * (s + 1)^2 ≤ Fintype.card F)
    (hqb : 3200 * (b + 1) ≤ Fintype.card F ∨ 8 * (m + 1) * (b + 1)^2 ≤ Fintype.card F)
    (locations : Fin k → Point F m) :
    ∃ π : Multiplicative (Binary n) →* unitary M,
      bitRealExpect μ (fun j => hsSq ((U (bitTag C m (input j))).val -
        (π (Multiplicative.ofAdd (v j))).val)) ≤
        codeConstant K * bitRealExpect
          (fourierDrawLaw C (combinedLaw V p (mixedLaw V p input μ) locations hm hs)) (drawDefect C U) := by
  obtain ⟨P, hP, hlegal, hbit⟩ := correct_from_game V p (prescribedCode v) μ input
    hK hrob hm hs hb hqs hqb locations C.lambda (gameA C U) (gameB C U)
    (gameBit C U) (gameView C U) (gameView_legal C U)
  let e := bitRealExpect (combinedLaw V p (mixedLaw V p input μ) locations hm hs)
    (combinedReject V C.lambda (gameA C U) (gameB C U) (gameBit C U) (gameView C U))
  change _ ≤ (6 * K + (12 * K + 4) * soundnessConstant) * e at hbit
  let A (i : Fin l) := namedAssignment U (rightTag C (.inr (input i)))
  have hzero (i : Fin l) : A i 0 = 1 := by simp [A, namedAssignment]
  obtain ⟨π, hπ⟩ := designatedMean_bound v μ P hP hlegal A hzero hbit
  have hstep (i : Fin l) : A i (fun _ => 1) = U (bitTag C m (input i)) :=
    dite_eq_right (by intro h; exact one_ne_zero (congrFun h ()))
  have eq : (fun j : Fin l => hsSq ((A j (fun _ => 1)).val -
      (π (Multiplicative.ofAdd (v j))).val)) =
      (fun j => hsSq ((U (bitTag C m (input j))).val -
        (π (Multiplicative.ofAdd (v j))).val)) := by
    funext j
    rw [hstep]
  change bitRealExpect μ (fun j : Fin l => hsSq ((A j (fun _ => 1)).val -
    (π (Multiplicative.ofAdd (v j))).val)) ≤ _ at hπ
  rw [eq] at hπ
  refine ⟨π, hπ.trans_eq ?_⟩
  rw [fourier_mean_defect, codeConstant]
  change 4 * ((6 * K + (12 * K + 4) * soundnessConstant) * e) =
    (2 * (6 * K + (12 * K + 4) * soundnessConstant)) * (2 * e)
  ring

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.fourier_mean_defect
#print axioms HaltingLCS.NativeGeneralComparison.fourier_stability
