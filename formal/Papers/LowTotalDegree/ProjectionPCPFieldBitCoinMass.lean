module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitDrawMass
public import Papers.LowTotalDegree.ProjectionPCPFieldBitLawNormalize
import Mathlib.Tactic

/-! A genuinely finite rational distribution for the literal encoded
constraint and occurrence law, without exposing private coin identities. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitCoinMass

open Finset ProjectionPCPFieldSampler
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDrawMass ProjectionPCPFieldBitLaw
open ProjectionPCPFieldBitLawNormalize
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Row" => Constraint (Width k : Name F m ℓ s → Type)

abbrev Coin (C : Config F m ℓ q) (s k : ℕ) :=
  (r : Draw F m ℓ s) × (Point (Width k (right C r)) Bit × Fin 4)

def coinRow (e : Coin C s k) : Row :=
  let er := equalityConstraint basis C e.1 e.2.1
  match clausePair basis C read hs hRead sign e.1 with
  | none => er
  | some (p, z) => ![er, er, p, z] e.2.2

theorem sampledConstraint_coin (hk : 2 ≤ k) (r : Draw F m ℓ s) (f : Row → ℝ) :
    sampledConstraint basis C read hs hRead sign r f =
      𝔼 v : Point (Width k (right C r)) Bit, 𝔼 j : Fin 4, f (coinRow basis C read hs hRead sign
        ⟨r, v, j⟩) := by
  let _ := width_point_nonempty hk (right C r)
  cases hpair : clausePair basis C read hs hRead sign r with
  | none =>
    rw [sampledConstraint_none basis C read hs hRead sign r _ hpair]
    simp only [coinRow, hpair, Fintype.expect_const, equalityAverage]
  | some p =>
    obtain ⟨p, z⟩ := p
    rw [sampledConstraint_some basis C read hs hRead sign r _ p z hpair]
    have h (v : Point (Width k (right C r)) Bit) :
        (𝔼 j : Fin 4, f (coinRow basis C read hs hRead sign ⟨r, v, j⟩)) =
          f (equalityConstraint basis C r v) / 2 + f p / 4 + f z / 4 := by
      simp only [coinRow, hpair, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four,
        Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    simp_rw [h, Finset.expect_add_distrib, ← Finset.expect_div, Fintype.expect_const,
      equalityAverage]


private theorem weighted_expect_sum {I : Type} [Fintype I] (w : ℝ) (f : I → ℝ) :
    w * (𝔼 i, f i) = ∑ i, w / (Fintype.card I : ℝ) * f i := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum]
  ring

private theorem weighted_expect2_sum {I J : Type} [Fintype I] [Fintype J]
    (w : ℝ) (f : I → J → ℝ) :
    w * (𝔼 i, 𝔼 j, f i j) =
      ∑ i, ∑ j, w / (Fintype.card I : ℝ) / (Fintype.card J : ℝ) * f i j := by
  simp only [weighted_expect_sum]

def coinMass (e : Coin C s k) : ℚ :=
  drawMass C e.1 / (Fintype.card (Point (Width k (right C e.1)) Bit) : ℚ) / 4

theorem constraintAverage_eq_sum (hk : 2 ≤ k) (f : Draw F m ℓ s → Row → ℝ) :
    constraintAverage basis C read hs hRead sign f =
      ∑ e : Coin C s k,
        (coinMass C e : ℝ) * f e.1 (coinRow basis C read hs hRead sign e) := by
  unfold constraintAverage
  rw [drawAverage_eq_sum]
  simp_rw [sampledConstraint_coin basis C read hs hRead sign hk]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  simpa only [coinMass, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Fintype.card_fin,
    Nat.cast_ofNat] using
    weighted_expect2_sum (drawMass C r : ℝ)
      (fun (v : Point (Width k (right C r)) Bit) (j : Fin 4) =>
        f r (coinRow basis C read hs hRead sign ⟨r, v, j⟩))

abbrev OccurrenceCoin := (e : Coin C s k) × Fin (coinRow basis C read hs hRead sign e).kind.arity

def occurrenceMass (a : OccurrenceCoin basis C read hs hRead sign) : ℚ :=
  coinMass C a.1 / ((coinRow basis C read hs hRead sign a.1).kind.arity : ℚ)

theorem occurrenceAverage_eq_sum (hk : 2 ≤ k)
    (f : Draw F m ℓ s → (c : Row) → Fin c.kind.arity → ℝ) :
    occurrenceAverage basis C read hs hRead sign f =
      ∑ a : OccurrenceCoin basis C read hs hRead sign,
        (occurrenceMass basis C read hs hRead sign a : ℝ) *
          f a.1.1 (coinRow basis C read hs hRead sign a.1) a.2 := by
  unfold occurrenceAverage
  rw [constraintAverage_eq_sum basis C read hs hRead sign hk]
  conv_rhs => rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  simpa only [occurrenceMass, Rat.cast_div, Rat.cast_natCast, Fintype.card_fin] using
    weighted_expect_sum (coinMass C e : ℝ) (f e.1 (coinRow basis C read hs hRead sign e))

end Papers.LowTotalDegree.ProjectionPCPFieldBitCoinMass

