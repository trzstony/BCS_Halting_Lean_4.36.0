module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitLawLinear
import Mathlib.Tactic

/-! Rational masses for the original hidden field coin law. All tagged
draws are finite even though raw visible curve-question names need not be. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitDrawMass

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldBitDraw
open BCSHalting LocalVerifierSampler
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}

abbrev TripleCoin (F : Type) [Field F] [Fintype F] [DecidableEq F] (m ℓ s : ℕ) :=
  (Job F m ℓ × Line F s × F) ⊕ ((Job F m ℓ × F × (Fin s → F) × F) ⊕
    (Job F m ℓ × F × (Fin s → F)))

def drawEquiv : Draw F m ℓ s ≃ TripleCoin F m ℓ s where
  toFun
    | .line j l t => .inl (j, l, t)
    | .inner j t w u => .inr (.inl (j, t, w, u))
    | .outer j t w => .inr (.inr (j, t, w))
  invFun
    | .inl (j, l, t) => .line j l t
    | .inr (.inl (j, t, w, u)) => .inner j t w u
    | .inr (.inr (j, t, w)) => .outer j t w
  left_inv r := by cases r <;> rfl
  right_inv d := by rcases d with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> rfl

instance drawFintype : Fintype (Draw F m ℓ s) :=
  Fintype.ofEquiv (TripleCoin F m ℓ s) drawEquiv.symm

def uniformMass {A : Type} [DecidableEq A] (u : Finset A) (a : A) : ℚ :=
  if a ∈ u then (u.card : ℚ)⁻¹ else 0

theorem uniformMass_expect {A : Type} [DecidableEq A] [Fintype A]
    (u : Finset A) (f : A → ℝ) :
    (∑ a, (uniformMass u a : ℝ) * f a) = u.expect f := by
  classical
  have hu : (univ : Finset A).filter (· ∈ u) = u := by
    ext a
    simp
  simp only [uniformMass, apply_ite, Rat.cast_inv, Rat.cast_natCast, Rat.cast_zero, ite_mul,
    zero_mul, ← Finset.sum_filter, hu, Finset.expect_eq_sum_div_card]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

def jobMass (j : Job F m ℓ) : ℚ :=
  match j with
  | .inl _ => (1 / 2 : ℚ) / Fintype.card (Line F m)
  | .inr _ => (1 / 2 : ℚ) / ℓ / Fintype.card (Fin m → F)

theorem jobAverage_eq_sum (f : Job F m ℓ → ℝ) :
    jobAverage f = ∑ j, (jobMass j : ℝ) * f j := by
  unfold jobAverage
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [jobMass, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.mul_sum, ← Finset.sum_div]
  ring


variable (C : Config F m ℓ q)

def drawMass : Draw F m ℓ s → ℚ
  | .line j l t => (1 / 3 : ℚ) * jobMass j * uniformMass univ l * uniformMass univ t
  | .inner j t w u => (1 / 3 : ℚ) * jobMass j * uniformMass (outerParameters C j) t *
      uniformMass univ w * uniformMass (innerAllowed C j) u
  | .outer j t w => (1 / 3 : ℚ) * jobMass j * uniformMass (outerParameters C j) t *
      uniformMass univ w

theorem drawAverage_eq_sum (f : Draw F m ℓ s → ℝ) :
    average C f = ∑ r, (drawMass C r : ℝ) * f r := by
  have h₁ :
      lineAverage (fun j l t => f (.line j l t)) =
        ∑ j : Job F m ℓ, ∑ l : Line F s, ∑ t : F,
          (jobMass j : ℝ) * ((uniformMass univ l : ℝ) *
            ((uniformMass univ t : ℝ) * f (.line j l t))) := by
    unfold lineAverage
    rw [jobAverage_eq_sum]
    simp_rw [← uniformMass_expect, Finset.mul_sum]
  have h₂ :
      innerAverage C (fun j t w u => f (.inner j t w u)) =
        ∑ j : Job F m ℓ, ∑ t : F, ∑ w : Fin s → F, ∑ u : F,
          (jobMass j : ℝ) * ((uniformMass (outerParameters C j) t : ℝ) *
            ((uniformMass univ w : ℝ) * ((uniformMass (innerAllowed C j) u : ℝ) *
              f (.inner j t w u)))) := by
    unfold innerAverage curveAverage
    rw [jobAverage_eq_sum]
    simp_rw [← uniformMass_expect, Finset.mul_sum]
  have h₃ :
      curveAverage C (fun j t w => f (.outer j t w)) =
        ∑ j : Job F m ℓ, ∑ t : F, ∑ w : Fin s → F,
          (jobMass j : ℝ) * ((uniformMass (outerParameters C j) t : ℝ) *
            ((uniformMass univ w : ℝ) * f (.outer j t w))) := by
    unfold curveAverage
    rw [jobAverage_eq_sum]
    simp_rw [← uniformMass_expect, Finset.mul_sum]
  unfold average fieldAverage
  rw [h₁, h₂, h₃]
  conv_rhs => rw [← Equiv.sum_comp drawEquiv.symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, drawEquiv, Equiv.coe_fn_symm_mk,
    drawMass, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, mul_assoc]
  simp_rw [← Finset.mul_sum]
  ring

end Papers.LowTotalDegree.ProjectionPCPFieldBitDrawMass

