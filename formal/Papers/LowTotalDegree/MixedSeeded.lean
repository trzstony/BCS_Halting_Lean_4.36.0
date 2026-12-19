module

public import Papers.LowTotalDegree.MixedBlockSoundness
import Mathlib.Tactic

/-! Exact averaging for a finite public seed, retaining the original Hilbert spaces. -/

@[expose] public section

namespace Papers.LowTotalDegree.MixedBlock

open Matrix Finset Cslib.PCP Cslib.Quantum
open scoped ComplexOrder

variable {X S ι κ Seed : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Seed]

local notation "D" => Matrix (ι × κ) (ι × κ) ℂ

/-- Three source conclusions averaged over a finite public seed. As in the source, the
projective measurements may use the seed but receive neither player's test question. -/
def SeededBounds (code : Finset (X → S)) (μ : Finset X → ℝ) (w : Seed → ℝ)
    (ρ : Seed → D) (Alice : Seed → Finset X → POVM (X → S) ι)
    (Bob : Seed → X → POVM S κ) (K : ℝ) : Prop :=
  ∃ (P : Seed → POVM (X → S) ι) (Q : Seed → POVM (X → S) κ),
    (∀ t, EndToEnd.IsProjPOVM (P t)) ∧ (∀ t, EndToEnd.IsProjPOVM (Q t)) ∧
    (∀ t v, v ∉ code → (P t).effect v = 0) ∧
    (∀ t v, v ∉ code → (Q t).effect v = 0) ∧
    (∑ t, w t * (∑ x, prob (ρ t) (P t) (Bob t x) (fun v y => v x ≠ y) / Fintype.card X)) ≤
      K * ∑ t, w t * loss (ρ t) μ (Alice t) (Bob t) ∧
    (∑ t, w t * prob (ρ t) (P t) (Q t) (fun v u => v ≠ u)) ≤
      K * ∑ t, w t * loss (ρ t) μ (Alice t) (Bob t) ∧
    (∑ t, w t * ∑ b, μ b * prob (ρ t) (Alice t b) (Q t) (fun g v => ∃ x ∈ b, g x ≠ v x)) ≤
      K * ∑ t, w t * loss (ρ t) μ (Alice t) (Bob t)

omit [DecidableEq S] in
/-- Pointwise three-bound witnesses imply their finite weighted averages with the same
constant. Nonnegative weights suffice; probability laws additionally sum to one. -/
theorem seeded_of_pointwise {code : Finset (X → S)} {μ : Finset X → ℝ}
    {w : Seed → ℝ} (hw : ∀ t, 0 ≤ w t)
    {ρ : Seed → D} {Alice : Seed → Finset X → POVM (X → S) ι}
    {Bob : Seed → X → POVM S κ} {K : ℝ}
    (h : ∀ t, ThreeBounds (ρ t) code μ (Alice t) (Bob t) K (loss (ρ t) μ (Alice t) (Bob t))) :
    SeededBounds code μ w ρ Alice Bob K := by
  classical
  choose P Q hP hQ hPs hQs h₁ h₂ h₃ using h
  refine ⟨P, Q, hP, hQ, hPs, hQs, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact sum_le_sum fun t _ => by
      simpa only [mul_left_comm K] using mul_le_mul_of_nonneg_left (h₁ t) (hw t)
  · rw [Finset.mul_sum]
    exact sum_le_sum fun t _ => by
      simpa only [mul_left_comm K] using mul_le_mul_of_nonneg_left (h₂ t) (hw t)
  · rw [Finset.mul_sum]
    exact sum_le_sum fun t _ => by
      simpa only [mul_left_comm K] using mul_le_mul_of_nonneg_left (h₃ t) (hw t)

/-- The mixed-state block theorem conditioned on each value of a finite public seed.
It gives projectors on the original local spaces for every seed, with the same constant
on each averaged experiment. -/
theorem block_seeded {code : Finset (X → S)} {allowed : Finset X → (X → S) → Prop}
    {μ : Finset X → ℝ} {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (w : Seed → ℝ) (hw : ∀ t, 0 ≤ w t) (ρ : Seed → D)
    (hρ : ∀ t, (ρ t).PosSemidef) (hρ1 : ∀ t, (ρ t).trace = 1)
    (Alice : Seed → Finset X → POVM (X → S) ι) (Bob : Seed → X → POVM S κ)
    (hLegal : ∀ t b, μ b ≠ 0 → ∀ g, ¬allowed b g → (Alice t b).effect g = 0) :
    SeededBounds code μ w ρ Alice Bob (EndToEnd.blockConstant R) := by
  refine seeded_of_pointwise hw fun t => ?_
  exact soundness (hρ t) (hρ1 t) h (Alice t) (Bob t) (hLegal t)


omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
/-- Affine-line soundness for a finite public seed, with no change to the constant. -/
theorem line_seeded (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) (hm : 1 ≤ m)
    (hq : 2 * d + 1 ≤ Fintype.card F) (R : ℝ) (hR : 1 ≤ R)
    (hcl : EndToEnd.Classical (EndToEnd.code F m d) EndToEnd.lineLaw R)
    (w : Seed → ℝ) (hw : ∀ t, 0 ≤ w t) (ρ : Seed → D)
    (hρ : ∀ t, (ρ t).PosSemidef) (hρ1 : ∀ t, (ρ t).trace = 1)
    (Alice : Seed → Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : Seed → (Fin m → F) → POVM F κ)
    (hLegal : ∀ t b, EndToEnd.lineLaw b ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g →
      (Alice t b).effect g = 0) :
    SeededBounds (EndToEnd.code F m d) EndToEnd.lineLaw w ρ Alice Bob
      (EndToEnd.blockConstant R) := by
  exact block_seeded (hyp_of_blockHyp (EndToEnd.lineHyp hm hq hR hcl))
    w hw ρ hρ hρ1 Alice Bob hLegal

end Papers.LowTotalDegree.MixedBlock
