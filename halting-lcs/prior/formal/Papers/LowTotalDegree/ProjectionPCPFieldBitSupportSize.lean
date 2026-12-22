module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitGameCoins
public import Papers.LowTotalDegree.ProjectionPCPFieldBitCorrectness
import Mathlib.Tactic

/-! Cardinality bounds for the actual finite support data of the short
projection verifier, before identifying repeated visible questions. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitSupportSize

open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDrawMass
open ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitGameCoins
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortOccurrence
open BCSHalting LocalVerifierSampler RecoveryPuncturedDesign

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ s q k : ℕ}

theorem line_card_le (n : ℕ) : Fintype.card (Line F n) ≤ (Fintype.card F) ^ (2 * n) := by
  let code (l : Line F n) := (LocalVerifierSampler.base l, LocalVerifierSampler.direction l)
  have hi : Function.Injective code := by
    intro l r h
    apply Subtype.ext
    rw [← LocalVerifierSampler.line_eq l, ← LocalVerifierSampler.line_eq r]
    exact congrArg (fun x : (Fin n → F) × (Fin n → F) => EndToEnd.line x.1 x.2) h
  have h := Fintype.card_le_of_injective code hi
  simpa only [Fintype.card_prod, Fintype.card_pi_const, ← pow_add, two_mul] using h

theorem job_card_le :
    Fintype.card (Job F m ℓ) ≤ Fintype.card F ^ (2 * m) + ℓ * Fintype.card F ^ m := by
  simpa only [Job, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_pi_const] using Nat.add_le_add_right (line_card_le (F := F) m)
      (ℓ * Fintype.card F ^ m)

theorem draw_card_le :
    Fintype.card (ProjectionPCPFieldBitDraw.Draw F m ℓ s) ≤
      (Fintype.card F ^ (2 * m) + ℓ * Fintype.card F ^ m) *
        ((Fintype.card F) ^ (2 * s) * Fintype.card F +
          Fintype.card F * Fintype.card F ^ s * Fintype.card F +
          Fintype.card F * Fintype.card F ^ s) := by
  rw [Fintype.card_congr drawEquiv]
  have hJ : Fintype.card (Line F m) + Fintype.card (Fin ℓ) * Fintype.card F ^ m =
      Fintype.card (Job F m ℓ) := by
    simp only [Job, Fintype.card_sum, Fintype.card_prod, Fintype.card_pi_const]
  simp only [TripleCoin, Fintype.card_sum, Fintype.card_prod, Fintype.card_pi_const]
  simp only [hJ]
  calc
    _ ≤ Fintype.card (Job F m ℓ) * (Fintype.card F ^ (2 * s) * Fintype.card F) +
        (Fintype.card (Job F m ℓ) * (Fintype.card F * (Fintype.card F ^ s * Fintype.card F)) +
          Fintype.card (Job F m ℓ) * (Fintype.card F * Fintype.card F ^ s)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (line_card_le (F := F) s))) _
    _ = Fintype.card (Job F m ℓ) *
        (Fintype.card F ^ (2 * s) * Fintype.card F +
          Fintype.card F * Fintype.card F ^ s * Fintype.card F +
          Fintype.card F * Fintype.card F ^ s) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ job_card_le

variable [Algebra Bit F] (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)

omit [DecidableEq F] in
include basis in
theorem field_card_eq : Fintype.card F = 2 ^ k := by
  simpa only [Fintype.card_pi_const, ZMod.card] using Fintype.card_congr basis.toEquiv

include basis in
theorem vector_card_le (i : Name F m ℓ s) :
    Fintype.card (Width k i → Bit) ≤ 2 * Fintype.card F ^ (4 * s + 1) := by
  have haux (a : ProjectionPCPFieldSampler.AliceQuestion F m ℓ s) : auxCount a ≤ 1 := by
    rcases a with _ | ⟨j, _, _⟩
    · simp [auxCount]
    · cases j <;> simp [auxCount]
  have hw : Fintype.card (Width k i) ≤ (4 * s + 1) * k + 1 := by
    cases i with
    | inl a =>
      rw [width_card]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right (allowedDegree_le a) 1))
        (haux a)
    | inr b =>
      change Fintype.card (Fin k) ≤ _
      rw [Fintype.card_fin, Nat.add_mul, one_mul]
      omega
  rw [Fintype.card_fun, ZMod.card, field_card_eq basis, ← pow_mul]
  rw [mul_comm 2, ← pow_succ, Nat.mul_comm k]
  exact Nat.pow_le_pow_right (by decide) hw

include basis in
theorem point_card_le (i : Name F m ℓ s) :
    Fintype.card (Point (Width k i) Bit) ≤ 2 * Fintype.card F ^ (4 * s + 1) :=
  (Fintype.card_subtype_le _).trans (vector_card_le basis i)

include basis in
theorem orderedPair_card_le (i : Name F m ℓ s) :
    Fintype.card (OrderedPair (Width k i) Bit) ≤ (2 * Fintype.card F ^ (4 * s + 1)) ^ 2 := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp only [Fintype.card_prod, pow_two]
  exact Nat.mul_le_mul (point_card_le basis i) (point_card_le basis i)

private theorem card_sigma_le {I : Type} [Fintype I] (β : I → Type) [∀ i, Fintype (β i)]
    (n : ℕ) (h : ∀ i, Fintype.card (β i) ≤ n) : Fintype.card (Sigma β) ≤ Fintype.card I * n := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : I, n := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

include basis in
theorem parityCoin_card_le :
    Fintype.card (Coin C s k) ≤ Fintype.card (ProjectionPCPFieldBitDraw.Draw F m ℓ s) *
      (4 * Fintype.card F) := by
  apply card_sigma_le
  intro r
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm 4]
  apply Nat.mul_le_mul_right
  change Fintype.card (Point (Fin k) Bit) ≤ Fintype.card F
  exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_pi_const, ZMod.card,
    field_card_eq basis])

open ProjectionPCPFieldBitLaw

variable (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

theorem occurrenceCoin_card_le :
    Fintype.card (OccurrenceCoin basis C read hs hRead sign) ≤
      Fintype.card (ProjectionPCPFieldBitDraw.Draw F m ℓ s) * (4 * Fintype.card F) * 3 := by
  refine (card_sigma_le _ 3 fun a => ?_).trans
    (Nat.mul_le_mul_right _ (parityCoin_card_le (s := s) basis C))
  rw [Fintype.card_fin]
  cases (coinRow basis C read hs hRead sign a).kind <;> simp [Kind.arity]

include basis in
theorem uniformCoin_card_le :
    Fintype.card (UniformCoin C s k) ≤
      Fintype.card (ProjectionPCPFieldBitDraw.Draw F m ℓ s) *
        (2 * ((2 * Fintype.card F ^ (4 * s + 1)) ^ 2 * 3)) := by
  apply card_sigma_le
  intro r
  have h : Fintype.card ((i : Fin 2) × OrderedPair (Width k (endpoint C r i)) Bit × Fin 3) ≤
      Fintype.card (Fin 2) * ((2 * Fintype.card F ^ (4 * s + 1)) ^ 2 * 3) := by
    apply card_sigma_le
    intro i
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right 3 (orderedPair_card_le basis (endpoint C r i))
  simpa only [Fintype.card_fin] using h

theorem repairCoin_card_le :
    Fintype.card (RepairCoin basis C read hs hRead sign) ≤
      Fintype.card (OccurrenceCoin basis C read hs hRead sign) *
        ((2 * Fintype.card F ^ (4 * s + 1)) * 3) := by
  apply card_sigma_le
  intro a
  rw [Fintype.card_prod, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  exact (Fintype.card_subtype_le _).trans (point_card_le basis
    (observedOccurrence basis C read hs hRead sign a).1)

end Papers.LowTotalDegree.ProjectionPCPFieldBitSupportSize

