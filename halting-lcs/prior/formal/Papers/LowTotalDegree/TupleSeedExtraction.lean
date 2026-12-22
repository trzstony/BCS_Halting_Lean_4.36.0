module

public import Papers.LowTotalDegree.TupleLineExperiment
public import Papers.LowTotalDegree.TuplePrediction
import Mathlib.Tactic

/-! Seedwise extraction in the `t = 0, v ≠ 0` branch of the five-prediction
reduction, with the exact cost (16K_{6R}\delta). -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset EndToEnd Matrix Cslib.Quantum BCSHalting
open scoped ComplexOrder

variable {F I U : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype U] {m d : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Pt" => (Fin m → F)
local notation "Sym" => (I → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- The distribution on the seed is retained. The two extracted projective
measurements depend only on that seed, never on a line or point question. -/
theorem five_prediction_line_extraction (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    {R δ : ℝ} (hR : 1 ≤ R) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (w : U → ℝ) (hw : ∀ u, 0 ≤ w u)
    (M : U → Finset Pt → Pt → POVM (Pt → Sym) ι) (B : U → Pt → POVM Sym κ)
    (hM : ∀ u s v, v ∈ lineDirs s → ∀ g, ¬Legal (tupleCode F I m d) s g →
      (M u s v).effect g = 0)
    {reject : Fin 8 → ℝ} (hn : ∀ t, 0 ≤ reject t) (hd : (∑ t, reject t) / 8 ≤ δ)
    (hl : (∑ u, w u * labeledLineLoss ρ (M u) (B u)) ≤ reject 0) :
    ∃ (P : U → POVM (Pt → Sym) ι) (Q : U → POVM (Pt → Sym) κ),
      (∀ u, IsProjPOVM (P u)) ∧ (∀ u, IsProjPOVM (Q u)) ∧
      (∀ u g, g ∉ tupleCode F I m d → (P u).effect g = 0) ∧
      (∀ u g, g ∉ tupleCode F I m d → (Q u).effect g = 0) ∧
      (∑ u, w u * (∑ x, MixedBlock.prob ρ (P u) (B u x) (fun g b => g x ≠ b) /
        Fintype.card Pt)) ≤ 16 * sharpBlockConstant (6 * R) * δ ∧
      (∑ u, w u * MixedBlock.prob ρ (P u) (Q u) (fun g g' => g ≠ g')) ≤
        16 * sharpBlockConstant (6 * R) * δ ∧
      (∑ u, w u * ∑ s, lineLaw s * MixedBlock.prob ρ (averageDirections (M u) s) (Q u)
        (fun g g' => ∃ x ∈ s, g x ≠ g' x)) ≤ 16 * sharpBlockConstant (6 * R) * δ := by
  classical
  have hu (u : U) := simultaneous_labeled_total_degree hm hq hR hcl hρ hρ1
    (M u) (B u) (hM u)
  choose P Q hP hQ hPC hQC h₁ h₂ h₃ using hu
  have hh := eight_branch_budget (r := 0) (predFail := fun _ => 0) hn hd hn hl
    (fun i => hn (predictionTag i))
  have hK : 0 ≤ sharpBlockConstant (6 * R) := by
    unfold sharpBlockConstant
    have hz : 0 ≤ (2 : ℝ) ^ 122 := by positivity
    have hp : 0 ≤ (1 + 6 * R) * (2 : ℝ) ^ 122 := mul_nonneg (by linarith) hz
    linarith
  have combine (f : U → ℝ) (he : ∀ u, f u ≤ sharpBlockConstant (6 * R) *
      (2 * labeledLineLoss ρ (M u) (B u))) : (∑ u, w u * f u) ≤
      16 * sharpBlockConstant (6 * R) * δ := by
    calc
      _ ≤ ∑ u, w u * (sharpBlockConstant (6 * R) * (2 * labeledLineLoss ρ (M u) (B u))) :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (he u) (hw u)
      _ = (2 * sharpBlockConstant (6 * R)) * ∑ u, w u * labeledLineLoss ρ (M u) (B u) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ (2 * sharpBlockConstant (6 * R)) * (8 * δ) :=
        mul_le_mul_of_nonneg_left hh.2.1 (by positivity)
      _ = _ := by ring
  exact ⟨P, Q, hP, hQ, hPC, hQC, combine _ h₁, combine _ h₂, combine _ h₃⟩

end Papers.LowTotalDegree.Tuple
