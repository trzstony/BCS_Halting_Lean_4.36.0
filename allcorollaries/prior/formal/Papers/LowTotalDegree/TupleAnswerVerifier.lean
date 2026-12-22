module

public import Papers.LowTotalDegree.TupleArrayDecoder
public import Papers.LowTotalDegree.TupleLineCoordinates
public import Papers.LowTotalDegree.TupleBlock
import Mathlib.Tactic

/-! The concrete five-prediction verifier. A line answer is a vector of exactly
`d+1` field coefficients for each of the `h+5` components. Bob's answer is
always exactly `h+5` field elements. A wrong constructor is rejected. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix MvPolynomial EndToEnd DiagonalSampling Cslib.Quantum
open scoped ComplexOrder

variable {F U X Y : Type} [Field F] {h d s : ℕ}

abbrev AnswerIndex (h : ℕ) := Fin 5 ⊕ Fin h

/-- The canonical (h=sum_i m_i+5+s) wire coordinate layout. -/
abbrev wireCount (m : Fin 5 → ℕ) (s : ℕ) : ℕ := (∑ i, m i) + 5 + s

def canonicalFiveLayout (m : Fin 5 → ℕ) (s : ℕ) : FiveLayout (Fin (wireCount m s)) where
  width := m
  address i k := Fin.castAdd s (Fin.castAdd 5 (finSigmaFinEquiv ⟨i, k⟩))
  literal i := Fin.castAdd s (Fin.natAdd (∑ j, m j) i)

theorem canonical_address_injective (m : Fin 5 → ℕ) (s : ℕ) (i : Fin 5) :
    Function.Injective ((canonicalFiveLayout m s).address i) := by
  intro a b e
  have hs := finSigmaFinEquiv.injective (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ e))
  exact (Sigma.mk.inj_iff.mp hs).2.eq

abbrev GateWire (m : Fin 5 → ℕ) (s : ℕ) (i : Fin s) : Fin (wireCount m s) :=
  Fin.natAdd ((∑ j, m j) + 5) i

/-- Interpret the exact finite wire representation of a univariate answer. -/
noncomputable def polynomialFromWire (c : Fin (d + 1) → F) : Polynomial F :=
  ∑ i, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

theorem polynomialFromWire_degree (c : Fin (d + 1) → F) :
    (polynomialFromWire c).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
    (Nat.le_of_lt_succ i.isLt))

theorem polynomialFromWire_surjective (p : Polynomial F) (hp : p.natDegree ≤ d) :
    polynomialFromWire (fun i : Fin (d + 1) => p.coeff i) = p := by
  unfold polynomialFromWire
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (p.coeff i) * Polynomial.X ^ i)]
  exact (p.as_sum_range_C_mul_X_pow' (by omega)).symm

/-- Field coefficients, one field value, or the fixed dummy answer. -/
inductive FiveAnswer (F : Type) (h d : ℕ) where
  | line (coeff : AnswerIndex h → Fin (d + 1) → F)
  | predict (value : F)
  | dummy
  deriving DecidableEq

/-- The verifier draws one original seed, two independent uniform field vectors, and
one independent uniform three-bit tag. -/
abbrev FiveDraw (U F : Type) (h : ℕ) := U × (Fin h → F) × (Fin h → F) × Fin 8

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)

abbrev FiveQuestion (L : FiveLayout (Fin h)) (U X Y F : Type) :=
  AliceView U X Y (Fin h → F) (fun i => Fin (L.width i) → F)

/-- The actual fixed acceptance identity check on Bob's submitted field values. -/
def identityAt (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (a : Sym) : Prop :=
  eval z G.acceptPoly * ∏ i, (a (Sum.inl i) - z (L.literal i)) =
    ∑ j, a (Sum.inr j) * z j * (1 - z j)

theorem identityAt_eval_tuple (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (g : Fin 5 → MvPolynomial (Fin h) F) (c : Fin h → MvPolynomial (Fin h) F) (z : Pt) :
    identityAt L G z (fun i => eval z (Sum.elim g c i)) ↔
      eval z (L.identityLeft G g) = eval z (certificateRight c) := by
  simp only [identityAt, FiveLayout.identityLeft, certificateRight, map_sum, map_mul, map_prod,
    Sum.elim_inl, Sum.elim_inr, map_sub, map_one, eval_X, booleanGenerator, mul_assoc]

variable [DecidableEq F]

/-- Alice's visible question in each tag, with the full direction in the line
tag and no checked point in her question. -/
noncomputable def fiveAliceQuestion (L : FiveLayout (Fin h)) (L₁ : U → X) (L₂ : U → Y)
    (u : U) (z v : Pt) (t : Fin 8) : FiveQuestion L U X Y F := by
  classical
  exact if ht₀ : t = 0 then AliceView.line u v
      (if hv : v = 0 then 0 else representativeLinear v (firstPivot v hv) z)
    else if ht : t.val ≤ 5 then
      let i : Fin 5 := ⟨t.val - 1, by
        have ht₀ : t.val ≠ 0 := fun h => by
          apply ht₀
          exact Fin.ext h
        omega⟩
      predictionView L₁ L₂ i u (z ∘ L.address i)
    else AliceView.dummy t

@[simp] theorem fiveAliceQuestion_line (L : FiveLayout (Fin h)) (L₁ : U → X) (L₂ : U → Y)
    (u : U) (z v : Pt) (hv : v ≠ 0) :
    fiveAliceQuestion L L₁ L₂ u z v 0 = AliceView.line u v
      (representativeLinear v (firstPivot v hv) z) := by
  classical
  simp [fiveAliceQuestion, hv]

@[simp] theorem fiveAliceQuestion_line_zero (L : FiveLayout (Fin h)) (L₁ : U → X) (L₂ : U → Y)
    (u : U) (z : Pt) :
    fiveAliceQuestion L L₁ L₂ u z 0 0 = AliceView.line u 0 0 := by
  classical
  simp [fiveAliceQuestion]

@[simp] theorem fiveAliceQuestion_prediction (L : FiveLayout (Fin h)) (L₁ : U → X) (L₂ : U → Y)
    (u : U) (z v : Pt) (i : Fin 5) :
    fiveAliceQuestion L L₁ L₂ u z v (predictionTag i) =
      predictionView L₁ L₂ i u (z ∘ L.address i) := by
  classical
  have ht₀ : predictionTag i ≠ 0 := by
    intro e
    have et := congrArg Fin.val e
    change i.val + 1 = 0 at et
    omega
  have ht : (predictionTag i).val ≤ 5 := by
    change i.val + 1 ≤ 5
    omega
  simp only [fiveAliceQuestion, dite_eq_right ht₀, dite_eq_left ht]
  congr 1

/-- A single branch comparison. On a zero direction the line comparison is
omitted, while malformed Alice answers still fail the format check. -/
noncomputable def fiveComparison (z v : Pt) (t : Fin 8) (a : FiveAnswer F h d)
    (b : Sym) : Prop := by
  classical
  exact if ht₀ : t = 0 then
    match a with
    | .line c => if hv : v = 0 then True else
      ∀ i, (polynomialFromWire (c i)).eval
        (z (firstPivot v hv) / v (firstPivot v hv)) = b i
    | _ => False
  else if ht : t.val ≤ 5 then
    let i : Fin 5 := ⟨t.val - 1, by
      have ht₀ : t.val ≠ 0 := fun h => by
        apply ht₀
        exact Fin.ext h
      omega⟩
    match a with
    | .predict x => x = b (Sum.inl i)
    | _ => False
  else
    match a with
    | .dummy => True
    | _ => False

/-- Bob's identity check is made in all eight branches. -/
noncomputable def fiveAccept (L : FiveLayout (Fin h)) (G : U → CircuitCheck (Fin h) s)
    (u : U) (z v : Pt) (t : Fin 8) (a : FiveAnswer F h d) (b : Sym) : Prop :=
  identityAt L (G u) z b ∧ fiveComparison z v t a b

/-- Each line branch uses only ( (h+5)(d+1) ) field coefficient slots. -/
theorem line_wire_count : Fintype.card (AnswerIndex h × Fin (d + 1)) = (h + 5) * (d + 1) := by
  simp [AnswerIndex, Nat.add_comm h 5]

end Papers.LowTotalDegree.Tuple
