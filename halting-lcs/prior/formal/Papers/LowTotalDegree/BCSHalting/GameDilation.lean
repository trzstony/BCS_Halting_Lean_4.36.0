module

public import Papers.LowTotalDegree.BCSHalting.VidickDilation
public import Papers.LowTotalDegree.BCSHalting.UpstreamGame
import Mathlib.Tactic

/-! The mixed-state transport for one common local dilation per party. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.GameDilation

open Matrix QuantumParallelRepetition
open scoped ComplexOrder Kronecker

variable {d e : Type} [Fintype d] [Fintype e] [DecidableEq d]

/-- The lifted state is still normalized and need not be pure. -/
def liftDensity (ρ : DensityMatrix d) (V : Matrix e d ℂ) (hV : Vᴴ * V = 1) :
    DensityMatrix e where
  matrix := V * ρ.matrix * Vᴴ
  positive := ρ.positive.mul_mul_conjTranspose_same V
  trace_one := by
    rw [Matrix.trace_mul_comm _ Vᴴ, ← Matrix.mul_assoc, hV, Matrix.one_mul, ρ.trace_one]

theorem trace_lift (ρ : DensityMatrix d) (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (P : Matrix e e ℂ) :
    trace ((liftDensity ρ V hV).matrix * P) = trace (ρ.matrix * (Vᴴ * (P * V))) := by
  change trace (V * ρ.matrix * Vᴴ * P) = _
  simpa only [Matrix.mul_assoc] using
    (Matrix.trace_mul_comm V (ρ.matrix * (Vᴴ * P)))

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B}

def IsProjective (S : Strategy G) : Prop :=
  (∀ x a, (S.aliceMeasurement x).effect a * (S.aliceMeasurement x).effect a =
    (S.aliceMeasurement x).effect a) ∧
  (∀ y b, (S.bobMeasurement y).effect b * (S.bobMeasurement y).effect b =
    (S.bobMeasurement y).effect b)

/-- The same joint outcome law can be realized by projectors and a fixed
dilated density, for every question pair. This is used for the unrestricted
value bound, not for recovery on the original spaces. -/
theorem exists_projective_strategy (S : Strategy G) (a₀ : A) (b₀ : B) :
    ∃ T : Strategy G, IsProjective T ∧
      ∀ x y a b, T.outcomeProbability x y a b = S.outcomeProbability x y a b := by
  classical
  choose P hPs hP₂ hP₁ hPC using
    (show ∃ P : X → A → Matrix (S.Alice × A) (S.Alice × A) ℂ,
      (∀ x a, star (P x a) = P x a) ∧
      (∀ x a, P x a * P x a = P x a) ∧ (∀ x, ∑ a, P x a = 1) ∧
      (∀ x a, (VidickDilation.ancillaEmbed S.Alice a₀)ᴴ *
        (P x a * VidickDilation.ancillaEmbed S.Alice a₀) = (S.aliceMeasurement x).effect a)
      from VidickDilation.exists_projective_dilation a₀
        (fun x => (S.aliceMeasurement x).positive) (fun x => (S.aliceMeasurement x).complete))
  choose Q hQs hQ₂ hQ₁ hQC using
    (show ∃ Q : Y → B → Matrix (S.Bob × B) (S.Bob × B) ℂ,
      (∀ y b, star (Q y b) = Q y b) ∧
      (∀ y b, Q y b * Q y b = Q y b) ∧ (∀ y, ∑ b, Q y b = 1) ∧
      (∀ y b, (VidickDilation.ancillaEmbed S.Bob b₀)ᴴ *
        (Q y b * VidickDilation.ancillaEmbed S.Bob b₀) = (S.bobMeasurement y).effect b)
      from VidickDilation.exists_projective_dilation b₀
        (fun y => (S.bobMeasurement y).positive) (fun y => (S.bobMeasurement y).complete))
  let U := VidickDilation.ancillaEmbed S.Alice a₀
  let V := VidickDilation.ancillaEmbed S.Bob b₀
  have hUV : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      VidickDilation.ancillaEmbed_isometry, VidickDilation.ancillaEmbed_isometry,
      Matrix.one_kronecker_one]
  let T : Strategy G :=
    { Alice := S.Alice × A
      Bob := S.Bob × B
      state := liftDensity S.state (U ⊗ₖ V) hUV
      aliceMeasurement x := ⟨P x, fun a => by
        have h := Matrix.posSemidef_conjTranspose_mul_self (P x a)
        rw [← Matrix.star_eq_conjTranspose, hPs, hP₂] at h
        exact h, hP₁ x⟩
      bobMeasurement y := ⟨Q y, fun b => by
        have h := Matrix.posSemidef_conjTranspose_mul_self (Q y b)
        rw [← Matrix.star_eq_conjTranspose, hQs, hQ₂] at h
        exact h, hQ₁ y⟩ }
  refine ⟨T, ⟨hP₂, hQ₂⟩, fun x y a b => ?_⟩
  change (trace ((liftDensity S.state (U ⊗ₖ V) hUV).matrix * (P x a ⊗ₖ Q y b))).re = _
  rw [trace_lift, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hPC, hQC]
  rfl

theorem exists_projective_win (S : Strategy G) (a₀ : A) (b₀ : B) :
    ∃ T : Strategy G, IsProjective T ∧ T.winProbability = S.winProbability := by
  obtain ⟨T, hT, h⟩ := exists_projective_strategy S a₀ b₀
  exact ⟨T, hT, by simp only [Strategy.winProbability, h]⟩

end Papers.LowTotalDegree.BCSHalting.GameDilation
