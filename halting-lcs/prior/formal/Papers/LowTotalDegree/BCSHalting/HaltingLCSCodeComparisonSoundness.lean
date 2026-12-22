module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparison
import Mathlib.Tactic

/-! The Fourier reconstruction gives the actual legal-view strategy, whose
mean rejection is half the mean defect before adding basis relations. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations

open Matrix Cslib.Quantum StrategyMatrix CVY CVY.Weighted
open CVYBase (Binary Bits maxDensity maxDensity_psd hsSq fourierPOVM coeffCoordinates
  fieldCoordinates bitCoordinates)
open HaltingLCSCodeView (Views Word Robust combinedReject correct_from_game)
open CVYFullWordWalk (eval)
open MixedBlock (prob)
open RecoveryDistance (prob_map)
open scoped BigOperators ComplexOrder

variable {k : ℕ} {R : Type} (V : Views k R)
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

local notation "F₀" => KField k
local notation "m₀" => bitOuterDim k
local notation "s₀" => bitInnerDim k
local notation "cf" => manuscriptFactor k
local notation "M" => Matrix D D ℂ
local notation "ρ" => maxDensity D

def aPOVM (U : Named V → unitary M) (a : AQ V) : POVM (Bits (IxA V a)) D :=
  transposePOVM (fourierPOVM (namedAssignment U (leftTag V a)))

def bPOVM (U : Named V → unitary M) (b : BQ k) : POVM (Bits (IxB b)) D :=
  fourierPOVM (namedAssignment U (rightTag V b))

def gameA (U : Named V → unitary M) (a : AliceQuestion F₀ k m₀ s₀) : POVM (Coefficients F₀ s₀) D :=
  mapOutcome (coeffCoordinates s₀).symm (aPOVM V U (.inl a))

def gameB (U : Named V → unitary M) (b : BobFieldQuestion F₀ k m₀ s₀) : POVM F₀ D :=
  mapOutcome fieldCoordinates.symm (bPOVM V U (.inl b))

def gameBit (U : Named V → unitary M) (i : Fin k) : POVM Bit D :=
  fourierBit (namedAssignment U (rightTag V (.inr i)))

def gameView (U : Named V → unitary M) (r : R) : POVM (Word (V.width r)) D :=
  mapOutcome (fun a => (viewCoordinates V r).symm a |>.val) (aPOVM V U (.inr r))

omit [Nonempty D] in
theorem gameView_legal (U : Named V → unitary M) (r : R) (a : Word (V.width r)) (ha : a ∉ V.legal r) :
    (gameView V U r).effect a = 0 := by
  apply mapOutcome_effect_zero
  intro x h
  exact ha (h ▸ ((viewCoordinates V r).symm x).property)

def fourierReject (U : Named V → unitary M) (t : T V) : ℝ :=
  prob ρ (aPOVM V U (aOf V t)) (bPOVM V U (bOf V t))
    (fun a b => leftCompare V t a ≠ rightCompare V t b)

omit [Nonempty D] in
theorem fourierReject_eq (U : Named V → unitary M) (t : T V) :
    fourierReject V U t =
      combinedReject V (concreteBitFunctional cf k) (gameA V U) (gameB V U)
        (gameBit V U) (gameView V U) t := by
  classical
  rcases t with ⟨ ⟨a,b,t⟩ | ⟨a,i⟩⟩ | ⟨r,j⟩
  · change _ = prob ρ (gameA V U a) (gameB V U b) (fun c y => coefficientEval s₀ t c ≠ y)
    rw [gameA, gameB]
    erw [prob_map maxDensity_psd]
    unfold fourierReject
    apply congrArg (prob ρ _ _)
    funext x y
    apply propext
    change fieldCoordinates (coefficientEval s₀ t ((coeffCoordinates s₀).symm x)) ≠ y ↔ _
    rw [← (fieldCoordinates (F := F₀)).apply_symm_apply y]
    simp only [LinearEquiv.symm_apply_apply]
    exact (fieldCoordinates (F := F₀)).injective.ne_iff
  · change _ = prob ρ (gameA V U a) (gameBit V U i)
      (fun c y => concreteBitFunctional cf k (coefficientEval s₀ 0 c) ≠ y)
    rw [gameA, gameBit, fourierBit]
    erw [prob_map maxDensity_psd]
    unfold fourierReject
    apply congrArg (prob ρ _ _)
    funext x y
    apply propext
    change bitCoordinates (concreteBitFunctional cf k
      (coefficientEval s₀ 0 ((coeffCoordinates s₀).symm x))) ≠ y ↔ _
    exact ⟨fun h he => h (funext fun u => by cases u; exact he),
      fun h he => h (congrFun he ())⟩
  · change _ = prob ρ (gameView V U r) (gameBit V U (V.index r j)) (fun a b => a j ≠ b)
    rw [gameView, gameBit, fourierBit, prob_map maxDensity_psd]
    unfold fourierReject
    apply congrArg (prob ρ _ _)
    funext x y
    apply propext
    change bitCoordinates (((viewCoordinates V r).symm x).val j) ≠ y ↔ _
    exact ⟨fun h he => h (funext fun u => by cases u; exact he),
      fun h he => h (congrFun he ())⟩

variable [Fintype R]

def drawDefect (U : Named V → unitary M) (d : FourierDraw V) : ℝ := hsSq ((eval U (fourierWord V d)).val - 1)

theorem fourier_mean_defect (U : Named V → unitary M) (δ : PMF (T V)) :
    bitRealExpect (fourierDrawLaw V δ) (drawDefect V U) =
      2 * bitRealExpect δ (combinedReject V (concreteBitFunctional cf k) (gameA V U)
        (gameB V U) (gameBit V U) (gameView V U)) := by
  rw [fourierDrawLaw_exact, ← realExpect_const_mul]
  apply congrArg (bitRealExpect δ)
  funext t
  rw [← fourierReject_eq]
  exact namedComparison_defect_exact U (leftTag V (aOf V t)) (rightTag V (bOf V t))
    (leftCompare V t) (rightCompare V t)

def codeConstant (K : ℝ) : ℝ := 2 * (6 * K + (12 * K + 4) * soundnessConstant)

theorem fourier_stability (U : Named V → unitary M) {n l : ℕ} (v : Fin l → Binary n) (p : PMF R)
    (input : Fin l → Fin k) (μ : PMF (Fin l)) {K : ℝ} (hK : 0 ≤ K)
    (hrob : Robust V p (prescribedCode v) μ input K) :
    ∃ π : Multiplicative (Binary n) →* unitary M,
      bitRealExpect μ (fun j => hsSq ((U (bitTag V (input j))).val -
        (π (Multiplicative.ofAdd (v j))).val)) ≤
        codeConstant K * bitRealExpect (fourierDrawLaw V (gameLaw V p input μ))
          (drawDefect V U) := by
  have hq := manuscriptField_quadratic k
  have hd := bitInnerDim_le_outerDegree k
  have hs : 8 * (s₀ + 1) * (s₀ + 1) ^ 2 ≤ Fintype.card F₀ := by
    apply le_trans _ hq
    gcongr; omega
  have hb : 8 * (m₀ + 1) * (bitOuterTestDegree k + 1) ^ 2 ≤ Fintype.card F₀ := by
    apply le_trans _ hq
    gcongr; omega
  obtain ⟨P,hP,hlegal,hbit⟩ := correct_from_game V p (prescribedCode v) μ input hK hrob
    (bitOuterDim_pos k) (bitInnerDim_pos k) (by rfl) (Or.inr hs) (Or.inr hb)
    (concreteLocations k) (concreteBitFunctional cf k) (gameA V U)
    (gameB V U) (gameBit V U) (gameView V U) (gameView_legal V U)
  let e := bitRealExpect (gameLaw V p input μ) (combinedReject V (concreteBitFunctional cf k)
    (gameA V U) (gameB V U) (gameBit V U) (gameView V U))
  change _ ≤ (6 * K + (12 * K + 4) * soundnessConstant) * e at hbit
  let A (i : Fin l) := namedAssignment U (rightTag V (.inr (input i)))
  have hzero (i : Fin l) : A i 0 = 1 := by simp [A, namedAssignment]
  obtain ⟨π,hπ⟩ := designatedMean_bound v μ P hP hlegal A hzero hbit
  have hstep (i : Fin l) : A i (fun _ => 1) = U (bitTag V (input i)) :=
    dite_eq_right (by intro h; exact one_ne_zero (congrFun h ()))
  have eq : (fun j : Fin l => hsSq ((A j (fun _ => 1)).val -
      (π (Multiplicative.ofAdd (v j))).val)) =
      (fun j => hsSq ((U (bitTag V (input j))).val -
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

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations
