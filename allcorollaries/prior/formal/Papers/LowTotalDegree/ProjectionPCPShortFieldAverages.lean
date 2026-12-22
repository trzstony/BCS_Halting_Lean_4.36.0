module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitMarginals
public import Papers.LowTotalDegree.ProjectionPCPFieldScore
public import Papers.LowTotalDegree.ProjectionPCPShortLaw
import Mathlib.Tactic

/-! The three abstract averages in the short projection argument are the
literal endpoint, occurrence, and constraint laws of the field verifier. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldAverages

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldScore
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLaw ProjectionPCPFieldBitLawLinear
open ProjectionPCPFieldBitMarginals
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortLaw
open BCSHalting.RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s k : ℕ}
variable (C : Config F m ℓ q) (hm : 0 < m) (hℓ : 0 < ℓ) (hs : 0 < s)
    (hq : 4 < Fintype.card F)

include hm hℓ hs hq in
theorem draw_const (a : ℝ) : average (s := s) C (fun _ => a) = a := by
  have h := drawAverage_scale C (s := s) a (fun _ => 1)
  have hOne : average (s := s) C (fun _ => 1) = 1 := fieldAverage_one C hm hℓ hs hq
  simpa only [mul_one, hOne] using h

include hm hℓ hs hq in
def endpoint : Average (Name F m ℓ s) where
  average f := endpointAverage C (fun _ => f)
  mono f g h := by
    apply drawAverage_mono C
    intro r
    exact div_le_div_of_nonneg_right (add_le_add (h (left C r)) (h (right C r))) (by norm_num)
  const a := by
    unfold endpointAverage
    simpa only [add_self_div_two] using draw_const C hm hℓ hs hq a
  add f g := by
    unfold endpointAverage
    rw [← drawAverage_add]
    apply congrArg (average C)
    funext r
    ring
  scale a f := by
    unfold endpointAverage
    rw [← drawAverage_scale]
    apply congrArg (average C)
    funext r
    ring

variable [Algebra Bit F] (basis : F ≃ₗ[Bit] (Fin k → Bit)) (read : F →ₗ[Bit] Bit)
    (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool) (hk : 2 ≤ k)

local notation "Row" => Constraint (Width k : Name F m ℓ s → Type)

include hk in
omit [Algebra Bit F] in
private theorem mask_nonempty (r : Draw F m ℓ s) :
    Nonempty (Point (Width k (right C r)) Bit) := by
  let v : Fin k → Bit := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0, by omega⟩)
  exact ⟨⟨v, hv⟩⟩

include hm hℓ hq hk in
theorem row_const (a : ℝ) :
    constraintAverage basis C read hs hRead sign (fun _ _ => a) = a := by
  unfold constraintAverage
  have h (r : Draw F m ℓ s) : sampledConstraint basis C read hs hRead sign r (fun _ => a) = a := by
    let _ := mask_nonempty C hk r
    have he : equalityAverage basis C r (fun _ => a) = a := Fintype.expect_const _
    cases hc : clausePair basis C read hs hRead sign r with
    | none => rw [sampledConstraint_none basis C read hs hRead sign r _ hc, he]
    | some p =>
      obtain ⟨p, z⟩ := p
      rw [sampledConstraint_some basis C read hs hRead sign r _ p z hc, he]
      ring
  simp_rw [h]
  exact draw_const C hm hℓ hs hq a

include hm hℓ hq hk in
def constraint : Average Row where
  average f := constraintAverage basis C read hs hRead sign (fun _ => f)
  mono _ _ h := constraintAverage_mono C basis read hs hRead sign (fun _ c => h c)
  const := row_const C hm hℓ hs hq basis read hRead sign hk
  add f g := constraintAverage_add C basis read hs hRead sign (fun _ => f) (fun _ => g)
  scale a f := constraintAverage_scale C basis read hs hRead sign a (fun _ => f)

include hm hℓ hq hk in
def occurrence : Average (Coordinate (Width k : Name F m ℓ s → Type)) where
  average f := occurrenceAverage basis C read hs hRead sign (fun _ c i => f (c.position i))
  mono _ _ h := occurrenceAverage_mono C basis read hs hRead sign (fun _ c i => h (c.position i))
  const a := by
    unfold occurrenceAverage
    have ha (c : Row) : (𝔼 _ : Fin c.kind.arity, a) = a := by
      have hp : 0 < c.kind.arity := by cases c.kind <;> norm_num [Kind.arity]
      let _ : Nonempty (Fin c.kind.arity) := ⟨⟨0, hp⟩⟩
      exact Fintype.expect_const _
    simp_rw [ha]
    exact row_const C hm hℓ hs hq basis read hRead sign hk a
  add f g := occurrenceAverage_add C basis read hs hRead sign
    (fun _ c i => f (c.position i)) (fun _ c i => g (c.position i))
  scale a f := occurrenceAverage_scale C basis read hs hRead sign a (fun _ c i => f (c.position i))

theorem occurrence_name_le (f : Name F m ℓ s → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (occurrence C hm hℓ hs hq basis read hRead sign hk).average (fun o => f o.1) ≤
      2 * (endpoint C hm hℓ hs hq).average f :=
  occurrence_name_le_twice_endpoint basis C read hs hRead sign hk (fun _ => f) (fun _ i => hf i)

end Papers.LowTotalDegree.ProjectionPCPShortFieldAverages
