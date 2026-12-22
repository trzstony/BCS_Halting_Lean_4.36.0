module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparison
import Mathlib.Tactic

/-! Honest linear label evaluation and exact triviality for every
positive-mass Fourier comparison. The view answers use their legal
subspace coordinates, not unconstrained raw answer bits. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations

open Matrix CVY CVY.Weighted
open CVYBase (Binary Bits coeffCoordinates fieldCoordinates bitCoordinates pulledMask
  pulledMask_pair)
open HaltingLCSCodeView (Views Word restrict combinedLaw mixedLaw)
open CVYFullWordWalk (eval)
open scoped BigOperators

variable {k n : ℕ} {R : Type} (V : Views k R)

local notation "F₀" => KField k
local notation "m₀" => bitOuterDim k
local notation "s₀" => bitInnerDim k
local notation "cf" => manuscriptFactor k

variable (g : Binary n →ₗ[Bit] Word k)
variable (hlegal : ∀ a r, restrict V r (g a) ∈ V.legal r)

def honestLeft (g : Binary n →ₗ[Bit] Word k)
    (hlegal : ∀ a r, restrict V r (g a) ∈ V.legal r) :
    (a : AQ V) → Binary n →ₗ[Bit] Bits (IxA V a)
  | .inl a => (coeffCoordinates s₀).toLinearMap.comp ((concreteBitAlice cf k a).comp g)
  | .inr r =>
    (viewCoordinates V r).toLinearMap.comp
      (((LinearMap.pi fun j => LinearMap.proj (V.index r j)).comp g).codRestrict
        (V.legal r) (fun a => hlegal a r))

def honestRight (g : Binary n →ₗ[Bit] Word k) : (b : BQ k) → Binary n →ₗ[Bit] Bits (IxB b)
  | .inl b => fieldCoordinates.toLinearMap.comp ((concreteBitBob cf k b).comp g)
  | .inr i => bitCoordinates.toLinearMap.comp ((LinearMap.proj i).comp g)

def labelOf (g : Binary n →ₗ[Bit] Word k)
    (hlegal : ∀ a r, restrict V r (g a) ∈ V.legal r) : Named V → Binary n
  | .inl ⟨a,t⟩ => pulledMask (honestLeft V g hlegal a) t.val
  | .inr ⟨b,t⟩ => pulledMask (honestRight g b) t.val

theorem label_bitTag {l : ℕ} (v : Fin l → Binary n) (input : Fin l → Fin k)
    (hinput : ∀ a j, g a (input j) = a ⬝ᵥ v j) (j : Fin l) :
    labelOf V g hlegal (bitTag V (input j)) = v j := by
  classical
  funext i
  have h := hinput (Pi.single i (1 : Bit)) j
  change ((CVYBase.maskFunctional (fun _ : Unit => 1)).comp
    (honestRight g (.inr (input j)))) (Pi.single i 1) = v j i
  change (fun _ : Unit => g (Pi.single i 1) (input j)) ⬝ᵥ (fun _ : Unit => (1 : Bit)) = v j i
  rw [dotProduct, Fintype.sum_unique, mul_one, h, single_dotProduct, one_mul]

variable [Fintype R]

omit [Fintype R] in
theorem honest_comparison {l : ℕ} (p : PMF R) (input : Fin l → Fin k) (μ : PMF (Fin l))
    {t : T V} (ht : t ∈ (gameLaw V p input μ).support) (x : Binary n) :
    leftCompare V t (honestLeft V g hlegal (aOf V t) x) =
      rightCompare V t (honestRight g (bOf V t) x) := by
  classical
  have hc (t' : BitTest F₀ k m₀ s₀) (ht' : Sum.inl t' ∈ (gameLaw V p input μ).support) :
      t' ∈ (concreteTestLaw k (mixedLaw V p input μ)).support := by
    unfold gameLaw combinedLaw at ht'
    obtain ⟨branch, _, hbranch⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht'
    cases branch
    · simp only [Bool.false_eq_true, ite_false] at hbranch
      obtain ⟨r, _, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hbranch
      obtain ⟨j, _, hj⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      cases hj
    · simp only [ite_true] at hbranch
      obtain ⟨q, hq, hqq⟩ := (PMF.mem_support_map_iff _ _ _).mp hbranch
      cases hqq
      exact hq
  rcases t with ⟨ ⟨a,b,u⟩ | ⟨a,i⟩⟩ | ⟨r,j⟩
  · have he := concrete_perfect k (mixedLaw V p input μ) (g x) (hc _ ht)
    change coefficientEval s₀ u (concreteBitAlice cf k a (g x)) =
      concreteBitBob cf k b (g x) at he
    change fieldCoordinates
      (coefficientEval s₀ u ((coeffCoordinates s₀).symm
        (coeffCoordinates s₀ (concreteBitAlice cf k a (g x))))) =
        fieldCoordinates (concreteBitBob cf k b (g x))
    rw [LinearEquiv.symm_apply_apply, he]
  · have he := concrete_perfect k (mixedLaw V p input μ) (g x) (hc _ ht)
    change (concreteBitFunctional cf k) (coefficientEval s₀ 0 (concreteBitAlice cf k a (g x))) =
      g x i at he
    change bitCoordinates ((concreteBitFunctional cf k)
      (coefficientEval s₀ 0 ((coeffCoordinates s₀).symm
        (coeffCoordinates s₀ (concreteBitAlice cf k a (g x)))))) = bitCoordinates (g x i)
    rw [LinearEquiv.symm_apply_apply, he]
  · change bitCoordinates (((viewCoordinates V r).symm
      (viewCoordinates V r ⟨restrict V r (g x), hlegal x r⟩)).val j) =
      bitCoordinates (g x (V.index r j))
    rw [LinearEquiv.symm_apply_apply]
    rfl

omit [Fintype R] in
theorem fourierWord_honest {l : ℕ} (p : PMF R) (input : Fin l → Fin k) (μ : PMF (Fin l))
    {r : CVYFullWordWalk.Word (Named V)} (hr : r ∈ (fourierLaw V (gameLaw V p input μ)).support) :
    eval (fun j => Multiplicative.ofAdd (labelOf V g hlegal j)) r = 1 := by
  obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  rcases d with ⟨t,w,a,b⟩
  unfold fourierDrawLaw at hd
  obtain ⟨t', ht', hsame⟩ := (PMF.mem_support_bind_iff _ _ _).mp hd
  obtain ⟨w', _, hsame'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsame
  obtain ⟨a', _, hsame''⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsame'
  obtain ⟨b', _, h⟩ := (PMF.mem_support_map_iff _ _ _).mp hsame''
  have htt : t' = t := congrArg Sigma.fst h
  exact namedComparisonWord_trivial (labelOf V g hlegal) (leftTag V (aOf V t))
    (rightTag V (bOf V t)) (honestLeft V g hlegal (aOf V t)) (honestRight g (bOf V t))
    (leftCompare V t) (rightCompare V t) (fun _ => rfl) (fun _ => rfl)
    (honest_comparison V g hlegal p input μ (htt ▸ ht')) w a b

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations
