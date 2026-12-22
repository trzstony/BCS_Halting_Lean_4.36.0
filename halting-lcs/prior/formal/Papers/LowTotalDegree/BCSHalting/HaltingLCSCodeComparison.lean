module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeFourier
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewGame
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitConcrete
import Mathlib.Tactic

/-! Mathematical comparison and Fourier samplers on the literal shared
bit questions of the half-CVY, half-legal-view game. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations

open CVY CVY.Weighted Cslib.Quantum StrategyMatrix Matrix
open CVYBase (Bits Binary FieldWidth fieldCoordinates coeffCoordinates bitCoordinates pulledMask
  maxDensity maxDensity_psd fourierPOVM)
open HaltingLCSCodeView (Views Word Robust mixedLaw CombinedTest combinedLaw
  combinedAlice combinedBob combinedReject correct_from_game restrict)
open MixedBlock (prob)
open RecoveryDistance (prob_map)
open scoped BigOperators ComplexOrder

variable {k : ℕ} {R : Type} (V : Views k R)

abbrev KField (k : ℕ) := ManuscriptField k

instance (k : ℕ) : Fintype (KField k) := Fintype.ofFinite _
noncomputable instance (k : ℕ) : DecidableEq (KField k) := Classical.decEq _

local notation "F₀" => KField k
local notation "m₀" => bitOuterDim k
local notation "s₀" => bitInnerDim k
local notation "cf" => manuscriptFactor k

abbrev AQ (_V : Views k R) := AliceQuestion F₀ k m₀ s₀ ⊕ R
abbrev BQ (k : ℕ) := BobQuestion (KField k) k (bitOuterDim k) (bitInnerDim k)
abbrev T := CombinedTest V F₀ m₀ s₀

def IxA : AQ V → Type
  | .inl _ => Fin (s₀ + 1) × FieldWidth F₀
  | .inr r => Fin (Module.finrank Bit (V.legal r))

def IxB : BQ k → Type
  | .inl _ => FieldWidth F₀
  | .inr _ => Unit

def IxW : T V → Type
  | .inl (.inl _) => FieldWidth F₀
  | .inl (.inr _) => Unit
  | .inr _ => Unit

instance (a : AQ V) : Fintype (IxA V a) := by cases a <;> unfold IxA <;> infer_instance
instance (a : AQ V) : DecidableEq (IxA V a) := by cases a <;> unfold IxA <;> infer_instance
instance (b : BQ k) : Fintype (IxB b) := by cases b <;> unfold IxB <;> infer_instance
instance (b : BQ k) : DecidableEq (IxB b) := by cases b <;> unfold IxB <;> infer_instance
instance (t : T V) : Fintype (IxW V t) := by
  rcases t with ⟨ ⟨a,b,u⟩ | ⟨a,i⟩⟩ | ⟨r,j⟩ <;> unfold IxW <;> infer_instance
instance (t : T V) : DecidableEq (IxW V t) := by
  rcases t with ⟨ ⟨a,b,u⟩ | ⟨a,i⟩⟩ | ⟨r,j⟩ <;> unfold IxW <;> infer_instance

def aOf : T V → AQ V := combinedAlice V
def bOf : T V → BQ k := combinedBob V

def viewCoordinates (r : R) : V.legal r ≃ₗ[Bit] Bits (IxA V (.inr r)) :=
  (Module.finBasis Bit (V.legal r)).equivFun

def leftCompare : (t : T V) → Bits (IxA V (aOf V t)) →ₗ[Bit] Bits (IxW V t)
  | .inl (.inl (_, _, u)) =>
    fieldCoordinates.toLinearMap.comp ((scalarRead s₀ u).comp (coeffCoordinates s₀).symm.toLinearMap)
  | .inl (.inr _) =>
    bitCoordinates.toLinearMap.comp ((bitRead s₀ (concreteBitFunctional cf k)).comp
      (coeffCoordinates s₀).symm.toLinearMap)
  | .inr ⟨r,j⟩ =>
    bitCoordinates.toLinearMap.comp ((LinearMap.proj j).comp
      ((V.legal r).subtype.comp (viewCoordinates V r).symm.toLinearMap))

def rightCompare : (t : T V) → Bits (IxB (bOf V t)) →ₗ[Bit] Bits (IxW V t)
  | .inl (.inl _) => LinearMap.id
  | .inl (.inr _) => LinearMap.id
  | .inr _ => LinearMap.id

abbrev LeftName := Σ a : AQ V, {p : Bits (IxA V a) // p ≠ 0}
abbrev RightName (k : ℕ) := Σ b : BQ k, {p : Bits (IxB b) // p ≠ 0}
abbrev Named := LeftName V ⊕ RightName k

def leftTag (a : AQ V) (p : {p : Bits (IxA V a) // p ≠ 0}) : Named V := .inl ⟨a,p⟩
def rightTag (b : BQ k) (p : {p : Bits (IxB b) // p ≠ 0}) : Named V := .inr ⟨b,p⟩

def bitTag (i : Fin k) : Named V := rightTag V (.inr i) ⟨fun _ => 1, by
  intro h
  exact one_ne_zero (congrFun h ())⟩

abbrev FourierDraw := Σ t : T V,
  Bits (IxW V t) × Bits (IxA V (aOf V t)) × Bits (IxB (bOf V t))

def fourierWord : FourierDraw V → CVYFullWordWalk.Word (Named V)
  | ⟨t, w, a, b⟩ =>
    namedComparisonWord (leftTag V (aOf V t)) (rightTag V (bOf V t))
      (pulledMask (leftCompare V t) w) a (pulledMask (rightCompare V t) w) b

theorem fourierWord_length (d : FourierDraw V) : (fourierWord V d).length ≤ 4 := by
  rcases d with ⟨t,w,a,b⟩
  exact namedComparisonWord_length _ _ _ _ _ _

variable [Fintype R]

def gameLaw {n : ℕ} (p : PMF R) (input : Fin n → Fin k) (μ : PMF (Fin n)) : PMF (T V) :=
  combinedLaw V p (mixedLaw V p input μ) (concreteLocations k) (bitOuterDim_pos k)
    (bitInnerDim_pos k)

def fourierDrawLaw (δ : PMF (T V)) : PMF (FourierDraw V) :=
  δ.bind fun t =>
    (bitUniform (Bits (IxW V t))).bind fun w =>
      (bitUniform (Bits (IxA V (aOf V t)))).bind fun a =>
        (bitUniform (Bits (IxB (bOf V t)))).map fun b => ⟨t,w,a,b⟩

def fourierLaw (δ : PMF (T V)) : PMF (CVYFullWordWalk.Word (Named V)) :=
  (fourierDrawLaw V δ).map (fourierWord V)

theorem fourierDrawLaw_exact (δ : PMF (T V)) (f : FourierDraw V → ℝ) :
    bitRealExpect (fourierDrawLaw V δ) f =
      bitRealExpect δ (fun t => 𝔼 w : Bits (IxW V t), 𝔼 a : Bits (IxA V (aOf V t)),
        𝔼 b : Bits (IxB (bOf V t)), f ⟨t,w,a,b⟩) := by
  simp [fourierDrawLaw, bitRealExpect_bind, bitRealExpect_map, bitRealExpect_uniform,
    Function.comp_apply]

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations
