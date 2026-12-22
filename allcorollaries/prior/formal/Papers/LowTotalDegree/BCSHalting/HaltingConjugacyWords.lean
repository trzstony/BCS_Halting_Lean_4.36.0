module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic

/-! Exact word identities for the first step of the base-game compiler.
Once each letter is an involution, leaves of relators are just variable names;
a long conjugacy may be imposed one letter at a time. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingConjugacyWords

variable {I G : Type} [Group G]

/-- Evaluate a finite relator with all inverse symbols already replaced
by involutory variable names. -/
def eval (x : I → G) (w : List I) : G := (w.map x).prod

@[simp] theorem eval_nil (x : I → G) : eval x [] = 1 := rfl

@[simp] theorem eval_cons (x : I → G) (i : I) (w : List I) :
    eval x (i :: w) = x i * eval x w := rfl

theorem eval_cross (x y : I → G) (h : ∀ i j, Commute (x i) (y j))
    (w : List I) (j : I) : Commute (eval x w) (y j) := by
  induction w with
  | nil => exact Commute.one_left _
  | cons i w ih => exact (h i j).mul_left ih

theorem eval_pointwise_mul (x y : I → G) (h : ∀ i j, Commute (x i) (y j))
    (w : List I) : eval (fun i => x i * y i) w = eval x w * eval y w := by
  induction w with
  | nil => simp only [eval_nil, one_mul]
  | cons i w ih =>
    simp only [eval_cons, ih]
    exact ((eval_cross x y h w i).symm.mul_mul_mul_comm _ _)

theorem eval_conj (x : I → G) (g : G) (w : List I) :
    eval (fun i => g * x i * g⁻¹) w = g * eval x w * g⁻¹ := by
  induction w with
  | nil => simp only [eval_nil, mul_one, mul_inv_cancel]
  | cons i w ih =>
    simp only [eval_cons]
    rw [ih]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Transport a word equation along any family of exact letter identities. -/
theorem eval_congr {x y : I → G} (h : ∀ i, x i = y i) (w : List I) : eval x w = eval y w :=
  congrArg (fun z => eval z w) (funext h)

/-- The conjugacy forced by a list of single-letter conjugations. It uses
the word in its original order and applies the innermost letter first. -/
def chain (x : I → G) : List I → G → G
  | [], z => z
  | i :: w, z => x i * chain x w z * x i

theorem chain_eq_conj (x : I → G) (hInv : ∀ i, x i * x i = 1)
    (w : List I) (z : G) :
    chain x w z = eval x w * z * (eval x w)⁻¹ := by
  induction w with
  | nil => simp [chain]
  | cons i w ih =>
    have hinv : (x i)⁻¹ = x i := inv_eq_of_mul_eq_one_right (hInv i)
    simp [chain, ih, mul_assoc, hinv]

/-- Each intermediate equals the stated partial conjugation, as dictated by
the finite list of local rows. This is convenient when interpreting fresh
variables of the compiled presentation in an arbitrary target group. -/
def ChainWitness (x : I → G) : List I → G → G → Prop
  | [], start, finish => start = finish
  | i :: w, start, finish => ∃ mid, ChainWitness x w start mid ∧ x i * mid * x i = finish

theorem chainWitness_iff (x : I → G) (w : List I) (start finish : G) :
    ChainWitness x w start finish ↔ chain x w start = finish := by
  induction w generalizing finish with
  | nil => rfl
  | cons i w ih =>
    change (∃ mid, ChainWitness x w start mid ∧ x i * mid * x i = finish) ↔
      x i * chain x w start * x i = finish
    constructor
    · rintro ⟨mid, hm, ho⟩
      simpa only [(ih _).mp hm] using ho
    · intro h
      exact ⟨chain x w start, (ih _).mpr rfl, h⟩

/-- The cross-commutations, twist comparison, and two commuting relator
tests force the original relator to vanish. No compactness or approximation
claim is used in this exact certificate. -/
theorem force_relator (x y : I → G) (s d₁ d₂ : G) (w : List I)
    (hCross : ∀ i j, Commute (x i) (y j))
    (hSwap : ∀ i, s * x i * s⁻¹ = y i)
    (hTwist : ∀ i, (d₁ * d₂) * x i * (d₁ * d₂)⁻¹ = x i * y i)
    (hCom₁ : Commute d₁ (eval x w)) (hCom₂ : Commute d₂ (eval x w)) :
    eval x w = 1 := by
  have hY : eval y w = 1 := by
    have h := (hCom₁.mul_left hCom₂).eq
    have heq : eval x w = eval x w * eval y w := by
      calc
        _ = (d₁ * d₂) * eval x w * (d₁ * d₂)⁻¹ := by rw [h, mul_inv_cancel_right]
        _ = eval (fun i => (d₁ * d₂) * x i * (d₁ * d₂)⁻¹) w :=
          (eval_conj x _ w).symm
        _ = eval (fun i => x i * y i) w := eval_congr hTwist w
        _ = _ := eval_pointwise_mul x y hCross w
    exact mul_left_cancel ((mul_one (eval x w)).trans heq)
      |>.symm
  have heq := (eval_conj x s w).symm.trans (eval_congr hSwap w)
  have hh : s * eval x w = s := by
    have h := congrArg (fun a => a * s) heq
    simpa only [hY, inv_mul_cancel_right, one_mul] using h
  exact mul_left_cancel (hh.trans (mul_one s).symm)

end Papers.LowTotalDegree.BCSHalting.HaltingConjugacyWords
