module

public import Papers.LowTotalDegree.BCSHalting.CVYBitPunctured
public import Papers.LowTotalDegree.StrategyOutcomes
import Mathlib.Tactic

/-! Original-state alternating chains, punctured restriction identification,
and final projective coarsening for the CVY bit decoder. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum StrategyMatrix
open RecoveryDistance (chain3 prob_map prob_mono)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder

variable {ι κ A B C D R : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Finite R]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- A three-edge state-preserving chain for four possibly unequal outcome
spaces, compared through deterministic readouts to one common space. -/
theorem cvyReadoutChain {ρ : Density} (hρ : ρ.PosSemidef)
    (M₀ : POVM A ι) (M₁ : POVM C ι) (N₀ : POVM B κ) (N₁ : POVM D κ)
    (f₀ : A → R) (f₁ : C → R) (g₀ : B → R) (g₁ : D → R) :
    prob ρ M₀ N₁ (fun a b => f₀ a ≠ g₁ b) ≤ 3 * (
      prob ρ M₀ N₀ (fun a b => f₀ a ≠ g₀ b) +
      prob ρ M₁ N₀ (fun a b => f₁ a ≠ g₀ b) +
      prob ρ M₁ N₁ (fun a b => f₁ a ≠ g₁ b)) := by
  classical
  let _ := Fintype.ofFinite R
  simpa only [prob_map hρ] using
    chain3 hρ (mapOutcome f₀ M₀) (mapOutcome f₁ M₁) (mapOutcome g₀ N₀) (mapOutcome g₁ N₁)

section Punctured

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- A punctured parameter test on the unchanged state proves whole polynomial
agreement, with the factor 6 for a three-edge alternating chain. The
endpoint measurements are fixed across the hidden parameter. -/
theorem cvyPuncturedChain {ρ : Density} (hρ : ρ.PosSemidef) (hq : 2 * d + 1 ≤ Fintype.card F)
    (M : POVM A ι) (N : POVM B κ) (p : A → Polynomial F) (r : B → Polynomial F)
    (hp : ∀ a, (p a).natDegree ≤ d) (hr : ∀ b, (r b).natDegree ≤ d)
    (B₀ : NonzeroParameter F → POVM F κ) (A₁ : NonzeroParameter F → POVM F ι) :
    prob ρ M N (fun a b => p a ≠ r b) ≤ 6 * (
      (𝔼 u : NonzeroParameter F, prob ρ M (B₀ u) (fun a z => (p a).eval u.val ≠ z)) +
      (𝔼 u : NonzeroParameter F, prob ρ (A₁ u) (B₀ u) (· ≠ ·)) +
      (𝔼 u : NonzeroParameter F, prob ρ (A₁ u) N (fun z b => z ≠ (r b).eval u.val))) := by
  let X (u : NonzeroParameter F) := prob ρ M (B₀ u) (fun a z => (p a).eval u.val ≠ z)
  let Y (u : NonzeroParameter F) := prob ρ (A₁ u) (B₀ u) (· ≠ ·)
  let Z (u : NonzeroParameter F) := prob ρ (A₁ u) N (fun z b => z ≠ (r b).eval u.val)
  let W (u : NonzeroParameter F) := prob ρ M N (fun a b => (p a).eval u.val ≠ (r b).eval u.val)
  calc
    _ ≤ 2 * (𝔼 u : NonzeroParameter F, W u) := prob_poly_ne_le_punctured hρ M N hq p r hp hr
    _ ≤ 2 * (𝔼 u : NonzeroParameter F, 3 * (X u + Y u + Z u)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact expect_le_expect fun u _ =>
        cvyReadoutChain hρ M (A₁ u) (B₀ u) N (fun a => (p a).eval u.val) id id
          (fun b => (r b).eval u.val)
    _ = _ := by
      change _ = 6 * ((𝔼 u : NonzeroParameter F, X u) + (𝔼 u : NonzeroParameter F, Y u) +
        (𝔼 u : NonzeroParameter F, Z u))
      rw [← Finset.mul_expect, expect_add_distrib, expect_add_distrib]
      ring

end Punctured

section Coarsen

variable {V : Type} [Fintype V] [Nonempty V] {k : ℕ}

/-- A projective whole-word decoder remains projective when its outcomes are
grouped into k bits. This is the last chain of the CVY bit-reading proof:
global agreement, the identified pointed restriction at its origin, and
the actual original bit comparison. -/
theorem cvyCoarsen_projective_bits {ρ : Density} (hρ : ρ.PosSemidef)
    (P : POVM A ι) (Q : POVM A κ) (hP : EndToEnd.IsProjPOVM P)
    (L : Fin k → V → POVM B ι) (Bob : Fin k → POVM Bit κ)
    (read : A → Fin k → Bit) (pointed : Fin k → V → B → Bit) (hk : 0 < k) :
    ∃ M : POVM (Fin k → Bit) ι, EndToEnd.IsProjPOVM M ∧
      (𝔼 i : Fin k, prob ρ M (Bob i) (fun a b => a i ≠ b)) ≤ 3 * (
        prob ρ P Q (· ≠ ·) +
        (𝔼 i : Fin k, 𝔼 v : V, prob ρ (L i v) Q (fun a b => pointed i v a ≠ read b i)) +
        (𝔼 i : Fin k, 𝔼 v : V, prob ρ (L i v) (Bob i) (fun a b => pointed i v a ≠ b))) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let M := mapOutcome read P
  let X := prob ρ P Q (· ≠ ·)
  let Y (i : Fin k) (v : V) := prob ρ (L i v) Q (fun a b => pointed i v a ≠ read b i)
  let Z (i : Fin k) (v : V) := prob ρ (L i v) (Bob i) (fun a b => pointed i v a ≠ b)
  let W (i : Fin k) := prob ρ M (Bob i) (fun a b => a i ≠ b)
  refine ⟨M, mapOutcome_isProj _ _ hP, ?_⟩
  have h (i : Fin k) (v : V) : W i ≤ 3 * (X + Y i v + Z i v) := by
    have he := prob_map hρ P (Bob i) read id (fun a b => a i ≠ b)
    rw [mapOutcome_id] at he
    change W i = _ at he
    have hc := cvyReadoutChain hρ P (L i v) Q (Bob i)
      (fun a => read a i) (pointed i v) (fun b => read b i) id
    rw [he]
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3))
    have hstep := prob_mono hρ P Q (worse := (· ≠ ·))
      (fun a b (hn : read a i ≠ read b i) heq => hn (congrArg (fun x => read x i) heq))
    change _ ≤ X at hstep
    change _ + Y i v + Z i v ≤ X + Y i v + Z i v
    linarith
  change (𝔼 i : Fin k, W i) ≤ 3 * (X + (𝔼 i : Fin k, 𝔼 v : V, Y i v) +
    (𝔼 i : Fin k, 𝔼 v : V, Z i v))
  calc
    _ = 𝔼 i : Fin k, 𝔼 _v : V, W i := by simp only [Fintype.expect_const]
    _ ≤ 𝔼 i : Fin k, 𝔼 v : V, 3 * (X + Y i v + Z i v) :=
      expect_le_expect fun i _ => expect_le_expect fun v _ => h i v
    _ = _ := by simp only [← Finset.mul_expect, expect_add_distrib, Fintype.expect_const]

end Coarsen

end Papers.LowTotalDegree.BCSHalting.CVY
