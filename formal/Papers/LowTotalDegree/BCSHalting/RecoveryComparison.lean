module

public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! The alternating comparisons and parity union bound from Section 9.3,
on the original spaces and density. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryComparison

open Matrix Finset Cslib.Quantum StrategyMatrix RecoveryDistance
open MixedBlock (prob)
open scoped ComplexOrder MatrixOrder

variable {ι κ A B C T : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype A] [Fintype B] [Fintype C] [Fintype T]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Compare bit readouts of two opposite-side answers. -/
noncomputable def disagree (ρ : Density) {U V : Type} [Fintype U] [Fintype V]
    (M : POVM U ι) (N : POVM V κ) (f : U → Bool) (g : V → Bool) : ℝ :=
  prob ρ M N (fun a b => f a ≠ g b)

theorem disagree_nonneg {ρ : Density} (hρ : ρ.PosSemidef) {U V : Type}
    [Fintype U] [Fintype V] (M : POVM U ι) (N : POVM V κ) (f : U → Bool) (g : V → Bool) :
    0 ≤ disagree ρ M N f g :=
  prob_nonneg hρ M N _

theorem disagree_flip_both (ρ : Density) {U V : Type} [Fintype U] [Fintype V]
    (M : POVM U ι) (N : POVM V κ) (f : U → Bool) (g : V → Bool) (c : Bool) :
    disagree ρ M N (fun a => c ^^ f a) (fun b => c ^^ g b) = disagree ρ M N f g := by
  have h (a b : Bool) : ((c ^^ a) ≠ (c ^^ b)) = (a ≠ b) := by
    cases c <;> cases a <;> cases b <;> decide
  simp only [disagree, h]

/-- The two original Alice measurements at x and y may use different
alphabets from each other and from the legal row answer. -/
theorem comparison_row {ρ : Density} (hρ : ρ.PosSemidef)
    (Ax : POVM A ι) (Dx : POVM A κ) (Ay : POVM B ι) (Dy : POVM B κ) (R : POVM C ι)
    (Z₀ Z₁ Z₂ : POVM Bool κ) (f₀ f₁ : A → Bool) (g : B → Bool) (z₀ z₁ z₂ : C → Bool)
    (c : Bool) (hLegal : ∀ a, z₂ a = (c ^^ (z₀ a ^^ z₁ a))) :
    disagree ρ Ax Dy (fun a => c ^^ (f₀ a ^^ f₁ a)) g ≤
      5 * (disagree ρ Ax Dx (fun a => f₀ a ^^ f₁ a) (fun a => f₀ a ^^ f₁ a) +
        3 * (disagree ρ Ax Dx f₀ f₀ + disagree ρ Ax Z₀ f₀ id + disagree ρ R Z₀ z₀ id +
          (disagree ρ Ax Dx f₁ f₁ + disagree ρ Ax Z₁ f₁ id + disagree ρ R Z₁ z₁ id)) +
        disagree ρ R Z₂ z₂ id + disagree ρ Ay Z₂ g id + disagree ρ Ay Dy g g) := by
  let p₀ (a : A) := f₀ a ^^ f₁ a
  let p (a : A) := c ^^ p₀ a
  have h0 := RecoveryDistance.chain3 hρ (mapOutcome z₀ R) (mapOutcome f₀ Ax)
    (mapOutcome id Z₀) (mapOutcome f₀ Dx)
  simp only [prob_map hρ, ← disagree.eq_def] at h0
  have h1 := RecoveryDistance.chain3 hρ (mapOutcome z₁ R) (mapOutcome f₁ Ax)
    (mapOutcome id Z₁) (mapOutcome f₁ Dx)
  simp only [prob_map hρ, ← disagree.eq_def] at h1
  have hu : disagree ρ R Dx z₂ p ≤ disagree ρ R Dx z₀ f₀ + disagree ρ R Dx z₁ f₁ := by
    apply prob_union_le hρ
    intro a b hab
    by_contra! hn
    exact hab (by simp only [hLegal a, p, p₀, hn.1, hn.2])
  have h5 := RecoveryDistance.chain5 hρ (mapOutcome p Ax) (mapOutcome z₂ R) (mapOutcome g Ay)
    (mapOutcome p Dx) (mapOutcome id Z₂) (mapOutcome g Dy)
  simp only [prob_map hρ, ← disagree.eq_def] at h5
  rw [show disagree ρ Ax Dx p p = disagree ρ Ax Dx p₀ p₀ from
    disagree_flip_both ρ Ax Dx p₀ p₀ c] at h5
  exact h5.trans (by linarith only [h0, h1, hu])

/-- Agreement of affine polynomials implies agreement of any fixed bit readout. -/
theorem disagree_le_answer {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM A ι) (N : POVM A κ) (f : A → Bool) :
    disagree ρ M N f f ≤ prob ρ M N (· ≠ ·) := by
  exact prob_mono hρ M N fun a b hab h => hab (congrArg f h)

noncomputable def avg (p : T → ℝ) (f : T → ℝ) : ℝ := ∑ t, p t * f t

theorem avg_mono {p : T → ℝ} (hp : ∀ t, 0 ≤ p t) {f g : T → ℝ}
    (h : ∀ t, f t ≤ g t) : avg p f ≤ avg p g :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (hp t)

theorem avg_add (p : T → ℝ) (f g : T → ℝ) :
    avg p (fun t => f t + g t) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_const_mul (p : T → ℝ) (f : T → ℝ) (c : ℝ) :
    avg p (fun t => c * f t) = c * avg p f := by
  simpa only [avg, mul_left_comm] using (mul_sum univ (fun t => p t * f t) c).symm

theorem avg_const {p : T → ℝ} (hp : ∑ t, p t = 1) (c : ℝ) :
    avg p (fun _ => c) = c := by
  simp only [avg, ← sum_mul, hp, one_mul]

/-- The averaged five-link comparison with the sharp coefficient 13 on the
x-local defect and coefficient 2 on the y-local defect. The three bit losses
come from the actual row POVM and the original variable POVMs. -/
theorem comparison_averaged {ρ : Density} (hρ : ρ.PosSemidef) {p : T → ℝ}
    (hp : ∀ t, 0 ≤ p t) (hp₁ : ∑ t, p t = 1)
    (Ax : POVM A ι) (Dx : POVM A κ) (Ay : POVM B ι) (Dy : POVM B κ)
    (R : T → POVM C ι) (Z₀ Z₁ Z₂ : T → POVM Bool κ)
    (f₀ f₁ : T → A → Bool) (g : T → B → Bool) (z₀ z₁ z₂ : T → C → Bool) (c : T → Bool)
    (hLegal : ∀ t a, z₂ t a = (c t ^^ (z₀ t a ^^ z₁ t a)))
    {errX errY : ℝ}
    (hX : prob ρ Ax Dx (· ≠ ·) ≤ errX) (hY : prob ρ Ay Dy (· ≠ ·) ≤ errY)
    (h₀ : avg p (fun t => disagree ρ Ax (Z₀ t) (f₀ t) id) ≤ errX)
    (h₁ : avg p (fun t => disagree ρ Ax (Z₁ t) (f₁ t) id) ≤ errX)
    (h₂ : avg p (fun t => disagree ρ Ay (Z₂ t) (g t) id) ≤ errY) :
    avg p (fun t => disagree ρ Ax Dy (fun a => c t ^^ (f₀ t a ^^ f₁ t a)) (g t)) ≤
      5 * (13 * errX + 2 * errY +
        3 * (avg p (fun t => disagree ρ (R t) (Z₀ t) (z₀ t) id) +
          avg p (fun t => disagree ρ (R t) (Z₁ t) (z₁ t) id) +
          avg p (fun t => disagree ρ (R t) (Z₂ t) (z₂ t) id))) := by
  have hrow (t : T) := comparison_row hρ Ax Dx Ay Dy (R t) (Z₀ t) (Z₁ t) (Z₂ t)
    (f₀ t) (f₁ t) (g t) (z₀ t) (z₁ t) (z₂ t) (c t) (hLegal t)
  have improve (t : T) :
      disagree ρ Ax Dy (fun a => c t ^^ (f₀ t a ^^ f₁ t a)) (g t) ≤
       5 * (errX +
          3 * (errX + disagree ρ Ax (Z₀ t) (f₀ t) id + disagree ρ (R t) (Z₀ t) (z₀ t) id +
            (errX + disagree ρ Ax (Z₁ t) (f₁ t) id + disagree ρ (R t) (Z₁ t) (z₁ t) id)) +
          disagree ρ (R t) (Z₂ t) (z₂ t) id + disagree ρ Ay (Z₂ t) (g t) id + errY) := by
    have hx₀ := (disagree_le_answer hρ Ax Dx (f₀ t)).trans hX
    have hx₁ := (disagree_le_answer hρ Ax Dx (f₁ t)).trans hX
    have hx₂ := (disagree_le_answer hρ Ax Dx (fun a => f₀ t a ^^ f₁ t a)).trans hX
    have hy := (disagree_le_answer hρ Ay Dy (g t)).trans hY
    linarith only [hrow t, hx₀, hx₁, hx₂, hy]
  have hi := avg_mono hp improve
  simp only [avg_add, avg_const_mul, avg_const hp₁] at hi
  have hz : 0 ≤ avg p (fun t => disagree ρ (R t) (Z₂ t) (z₂ t) id) :=
    sum_nonneg fun t _ => mul_nonneg (hp t) (disagree_nonneg hρ _ _ _ _)
  linarith only [hi, h₀, h₁, h₂, hz]

end Papers.LowTotalDegree.BCSHalting.RecoveryComparison
