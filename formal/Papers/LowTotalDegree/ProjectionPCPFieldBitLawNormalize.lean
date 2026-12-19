module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitLawLinear
public import Papers.LowTotalDegree.ProjectionPCPFieldScore
import Mathlib.Tactic

/-! Normalization and nonempty conditional parity, ordered-triple, and
repair samplers for the exact short projection game. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitLawNormalize

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldScore
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDual
open ProjectionPCPFieldBitLaw ProjectionPCPFieldBitLawLinear
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s k : ℕ}
variable (C : Config F m ℓ q)

theorem drawAverage_const (hm : 0 < m) (hℓ : 0 < ℓ) (hs : 0 < s) (hq : 4 < Fintype.card F)
    (a : ℝ) : average (s := s) C (fun _ => a) = a := by
  have he : average (s := s) C (fun _ => 1) = 1 :=
    fieldAverage_one C hm hℓ hs hq
  have h := drawAverage_scale C a (fun _ : Draw F m ℓ s => 1)
  simpa only [mul_one, he] using h

theorem width_point_nonempty (hk : 2 ≤ k) (i : Name F m ℓ s) :
    Nonempty (Point (Width k i) Bit) := by
  have h : 0 < Fintype.card (Width k i) := (by decide : 0 < 2).trans_le (width_card_ge hk i)
  let x := Classical.choice (Fintype.card_pos_iff.mp h)
  refine ⟨⟨fun _ => 1, fun he => ?_⟩⟩
  exact one_ne_zero (congrFun he x)

variable [Algebra Bit F] (basis : F ≃ₗ[Bit] (Fin k → Bit))
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Row" => Constraint (Width k : Name F m ℓ s → Type)

theorem sampledConstraint_const (hk : 2 ≤ k) (r : Draw F m ℓ s) (a : ℝ) :
    sampledConstraint basis C read hs hRead sign r (fun _ => a) = a := by
  let _ := width_point_nonempty hk (right C r)
  simp only [sampledConstraint, equalityAverage, Fintype.expect_const]
  split <;> ring

theorem constraintAverage_const (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hq : 4 < Fintype.card F) (a : ℝ) : constraintAverage basis C read hs hRead sign
      (fun _ _ => a) = a := by
  unfold constraintAverage
  have h : (fun r : Draw F m ℓ s =>
      sampledConstraint basis C read hs hRead sign r (fun _ => a)) = fun _ => a :=
    funext fun r => sampledConstraint_const C basis read hs hRead sign hk r a
  rw [h]
  exact drawAverage_const C hm hℓ hs hq a

theorem occurrenceAverage_const (hk : 2 ≤ k) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hq : 4 < Fintype.card F) (a : ℝ) : occurrenceAverage basis C read hs hRead sign
      (fun _ _ _ => a) = a := by
  unfold occurrenceAverage
  have hc (c : Row) : (𝔼 _ : Fin c.kind.arity, a) = a := by
    cases c.kind <;> exact Fintype.expect_const _
  have he : (fun (_ : Draw F m ℓ s) (c : Row) => 𝔼 _ : Fin c.kind.arity, a) =
      (fun _ _ => a) := funext fun _ => funext hc
  rw [he]
  exact constraintAverage_const C basis read hs hRead sign hk hm hℓ hq a

end Papers.LowTotalDegree.ProjectionPCPFieldBitLawNormalize

