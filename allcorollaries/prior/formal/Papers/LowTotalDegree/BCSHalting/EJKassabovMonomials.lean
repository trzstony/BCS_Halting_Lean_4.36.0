module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovRectangularAction
public import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Finite word cutoffs in the additive basis of the free binary
algebra, including the passage from fixation of every monomial
translation to fixation of every polynomial translation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovMonomials

open EJKassabovRectangularAction CorrectedCodeMatrixAction HilbertSubgroupProjection

variable {X : Type*}

abbrev WordsBelow (X : Type*) (n : ℕ) := {w : List X // w.length < n}

def boundedWordCode {n : ℕ} (w : WordsBelow X n) : Σ k : Fin n, Fin k.val → X :=
  ⟨⟨w.val.length, w.property⟩, w.val.get⟩

theorem boundedWordCode_injective (n : ℕ) :
    Function.Injective (boundedWordCode (X := X) (n := n)) := by
  intro u v h
  have he := congrArg (fun w : Σ k : Fin n, Fin k.val → X => List.ofFn w.2) h
  change List.ofFn u.val.get = List.ofFn v.val.get at he
  exact Subtype.ext (by simpa only [List.ofFn_get] using he)

instance [Finite X] (n : ℕ) : Finite (WordsBelow X n) :=
  Finite.of_injective _ (boundedWordCode_injective n)

def monomial (w : List X) : FreeAlgebra (ZMod 2) X :=
  (w.map (FreeAlgebra.ι (ZMod 2))).prod

@[simp] theorem monomial_nil : monomial ([] : List X) = 1 := rfl

@[simp] theorem monomial_cons (x : X) (w : List X) :
    monomial (x :: w) = FreeAlgebra.ι (ZMod 2) x * monomial w := rfl

theorem monomial_append (u v : List X) : monomial (u ++ v) = monomial u * monomial v := by
  rw [monomial, List.map_append, List.prod_append]
  rfl

private theorem sum_monomials_append_left (u : List X) (v : List (List X)) :
    ((v.map (u ++ ·)).map monomial).sum = monomial u * (v.map monomial).sum := by
  induction v with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons, List.sum_cons, monomial_append, ih, mul_add]

theorem sum_monomials_mul (u v : List (List X)) :
    ((u.flatMap fun w => v.map (w ++ ·)).map monomial).sum =
      (u.map monomial).sum * (v.map monomial).sum := by
  induction u with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      sum_monomials_append_left, List.map_cons, List.sum_cons, ih, add_mul]

theorem finite_monomial_expansion (a : FreeAlgebra (ZMod 2) X) :
    ∃ l : List (List X), (l.map monomial).sum = a := by
  induction a using FreeAlgebra.induction with
  | grade0 x =>
    fin_cases x
    · exact ⟨[], (map_zero (algebraMap (ZMod 2) (FreeAlgebra (ZMod 2) X))).symm⟩
    · refine ⟨[[]], ?_⟩
      change (1 + 0 : FreeAlgebra (ZMod 2) X) =
        algebraMap (ZMod 2) (FreeAlgebra (ZMod 2) X) (1 : ZMod 2)
      rw [add_zero, map_one]
  | grade1 x => exact ⟨[[x]], by simp⟩
  | add a b ha hb =>
    obtain ⟨l, hl⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨l ++ m, by simp [hl, hm]⟩
  | mul a b ha hb =>
    obtain ⟨l, hl⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨l.flatMap (fun w => m.map (w ++ ·)), by rw [sum_monomials_mul, hl, hm]⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem polynomial_translation_fixed
    (U : elementary (I ⊕ J) (FreeAlgebra (ZMod 2) X) →* H ≃ₗᵢ[ℝ] H)
    (v : H) (i : I) (j : J)
    (hw : ∀ w : List X, U (upper (Matrix.single i j (monomial w))) v = v)
    (a : FreeAlgebra (ZMod 2) X) :
    U (upper (Matrix.single i j a)) v = v := by
  obtain ⟨l, hl⟩ := finite_monomial_expansion a
  rw [← hl]
  clear hl a
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Matrix.single_zero, upper_zero, map_one]
    rfl
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.single_add, upper_add, act_mul, ih, hw]

end Papers.LowTotalDegree.BCSHalting.EJKassabovMonomials
