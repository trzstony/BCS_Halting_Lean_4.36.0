module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY
set_option linter.style.whitespace false

/-- Algebraic iteration of (cvy:rec). In this form the potentially
negative quantity d − γu causes no sign assumption. -/
theorem iterate (e : ℕ → ℝ) (d u γ B : ℝ)
    (hg : 0 ≤ 1-γ) (hB : 0 < B) (hα : 0 ≤ 1 - (1-γ)/B) (he : e 0 = 0)
    (h : ∀ j, d ≤ (1-γ)*e j + γ*u + B*(e (j+1)-e j))
    (n : ℕ) :
    (1 - (1 - (1-γ)/B)^n)*(d-γ*u) ≤ (1-γ)*e n := by
  let a := 1 - (1-γ)/B
  change (1 - a^n)*(d-γ*u) ≤ (1-γ)*e n
  induction n with
  | zero => simp [he]
  | succ j ih =>
      have step := mul_le_mul_of_nonneg_left (h j) hg
      have prev := mul_le_mul_of_nonneg_left ih (mul_nonneg hα hB.le)
      have hid : a * B = B - (1-γ) := by
        dsimp [a]
        field_simp
      have comb :
          B*((1 - a^(j+1))*(d-γ*u) - (1-γ)*e (j+1)) ≤ 0 := by
        rw [pow_succ]
        suffices hh :
            B*((1 - a^j*a)*(d-γ*u) - (1-γ)*e (j+1)) =
              ((1-γ)*d - (1-γ)*((1-γ)*e j + γ*u + B*(e (j+1)-e j))) +
              (a*B)*((1-a^j)*(d-γ*u) - (1-γ)*e j) by
          rw [hh]
          linarith only [step, prev]
        generalize a^j = z
        linear_combination ((1-γ)*e j - (d-γ*u)) * hid
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (by simpa only [mul_comm B] using comb) hB)

/-- The square/walk mixture has defect at least twice the optimum error
parameter, assuming the manuscript's terminal power bound. -/
theorem terminal_mix (d u γ t e : ℝ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/2) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (ht : 0 ≤ t) (ht' : t ≤ γ/4)
    (he : (1-t)*(d-γ*u) ≤ (1-γ)*e) :
    d ≤ (1-2*γ/3)*e + 4*γ/3*u := by
  let a := 1-2*γ/3
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hθ₁ : 1-γ ≤ a*(1-t) := by
    have hm := mul_le_mul_of_nonneg_left ht' ha
    have hg₂ := mul_nonneg hg hg
    dsimp [a] at hm ⊢
    nlinarith
  have hθ₂ : a*(1-t) ≤ 4/3*(1-γ) := by
    have hm := mul_nonneg ha ht
    dsimp [a] at hm ⊢
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hθ₁ hd
  have h₂ := mul_le_mul_of_nonneg_right hθ₂ (mul_nonneg hg hu)
  have h₃ := mul_le_mul_of_nonneg_left he ha
  have hpos : 0 < 1-γ := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hpos
  change (1-γ) * (a*e + 4*γ/3*u - d) ≥ 0
  nlinarith only [h₁,h₂,h₃]

end Papers.LowTotalDegree.BCSHalting.CVY
