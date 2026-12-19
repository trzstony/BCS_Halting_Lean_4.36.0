module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORSoundness
public import Papers.LowTotalDegree.BCSHalting.RepetitionIntegration
import Papers.LowTotalDegree.BCSHalting.RepetitionProof.Part08
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Constant repetition in the three-player XOR reduction. The only
complexity-theoretic premise needed by the analytic transfer is the fixed
positive gap and finite fixed answer alphabets of the projection game. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORRepetition

open QuantumParallelRepetition RepetitionGapArithmetic
open Finset

/-- The repetition count is a rational computation on fixed data; it does
not inspect the question sets, the game table, or the input formula. -/
def constantCount (C g : ℚ) (M L : ℕ) : ℕ :=
  (Int.ceil ((L : ℚ) / (C * (g / (M : ℚ)) ^ 13))).toNat + 1

private theorem constantCount_bound (C g : ℚ) (M L : ℕ)
    (hC : 0 < C) (hg : 0 < g) (hM : 0 < M) :
    (L : ℝ) ≤ (C : ℝ) * ((g : ℝ) / (M : ℝ)) ^ 13 * constantCount C g M L := by
  let q : ℚ := (L : ℚ) / (C * (g / (M : ℚ)) ^ 13)
  have hq : 0 ≤ q := by unfold q; positivity
  have hi : 0 ≤ ⌈q⌉ := Int.ceil_nonneg hq
  have hle : q ≤ (constantCount C g M L : ℚ) := by
    have hh := Int.le_ceil q
    rw [← Int.toNat_of_nonneg hi, Int.cast_natCast] at hh
    exact hh.trans (by simp [constantCount, q])
  have hle' : (L : ℝ) / ((C : ℝ) * ((g : ℝ) / (M : ℝ)) ^ 13) ≤
      (constantCount C g M L : ℝ) := by exact_mod_cast hle
  rw [div_le_iff₀ (by positivity), mul_comm] at hle'
  exact hle'

/-- For any fixed alphabet bound, fixed gap, and fixed target, one repetition
count works uniformly for all question tables and distributions. -/
theorem exists_constant_repetition (M : ℕ) (g : ℚ) (τ : ℝ)
    (hM : 0 < M) (hg : 0 < (g : ℝ)) (hτ : 0 < τ) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B],
        Nonempty A → Nonempty B → ∀ G : Game X Y A B,
        Fintype.card A * Fintype.card B ≤ M →
        (g : ℝ) ≤ 1 - entangledValue G → entangledValue (G.repeat k) ≤ τ := by
  obtain ⟨c, hc, hrep⟩ := distributionUniformExponential
  obtain ⟨C, hC, hCc, _⟩ := exists_rational_constant c hc
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hτ (by norm_num : (1 / 2 : ℝ) < 1)
  let k := constantCount C g M L
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨k, hk, ?_⟩
  intro X Y A B _ _ _ _ hA hB G hM' hgap
  let _ := hA
  let _ := hB
  let δ := 1 - entangledValue G
  let N := Fintype.card A * Fintype.card B
  have hN : 1 ≤ (N : ℝ) := by
    exact_mod_cast (Nat.mul_pos Fintype.card_pos Fintype.card_pos : 0 < N)
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast hM'
  have hδ : δ ≤ 1 := sub_le_self _ (entangledValue_nonneg G)
  have hb := gap_absorbs_alphabet (g : ℝ) δ N M hg hgap hδ hN hNM
  have hw := mul_le_mul hCc hb (by positivity) hc.le
  have hL' : (L : ℝ) ≤ c * (δ ^ 13 / (δ + Real.log N)) * k :=
    (constantCount_bound C g M L (by exact_mod_cast hC) (by exact_mod_cast hg) hM).trans
      (mul_le_mul_of_nonneg_right hw (by positivity))
  have hval := hrep G hA hB (hg.trans_le hgap) k hk
  rw [← Nat.cast_mul] at hval
  have hval' : entangledValue (G.repeat k) ≤ Real.exp (-(c * (δ ^ 13 / (δ + Real.log N)) * k)) := by
    simpa only [neg_mul, repeatedEntangledValue, δ, N] using hval
  have hExp : Real.exp (-(L : ℝ)) ≤ (1 / 2 : ℝ) ^ L := by
    rw [← mul_neg_one, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le _
  exact ((hval'.trans (Real.exp_le_exp.mpr (neg_le_neg hL'))).trans hExp).trans hL.le

/-- Repeating a graph-of-a-projection predicate gives exactly the pointwise
repeated projection on answer tuples. -/
theorem repeat_projection {X Y A B : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (π : X → Y → A → B)
    (hπ : ∀ x y a b, G.predicate x y a b = true ↔ b = π x y a)
    (k : ℕ) (xs : Fin k → X) (ys : Fin k → Y) (as : Fin k → A) (bs : Fin k → B) :
    (G.repeat k).predicate xs ys as bs = true ↔
      bs = fun i => π (xs i) (ys i) (as i) := by
  rw [Game.repeat_predicate_eq_true]
  simp only [hπ, funext_iff]

/-- Deterministic perfect labels on the support remain perfect after
repetition, with each player's labels still depending only on its question. -/
theorem repeated_perfect_labels {X Y A B : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G : Game X Y A B)
    (a : X → A) (b : Y → B)
    (hwin : ∀ x y, 0 < G.questionWeight x y → G.predicate x y (a x) (b y) = true)
    (k : ℕ) (xs : Fin k → X) (ys : Fin k → Y)
    (hw : 0 < (G.repeat k).questionWeight xs ys) :
    (G.repeat k).predicate xs ys (a ∘ xs) (b ∘ ys) = true := by
  rw [Game.repeat_predicate_eq_true]
  intro i
  apply hwin
  apply lt_of_le_of_ne (G.weight_nonneg (xs i) (ys i))
  intro hzero
  rw [Game.repeat_questionWeight, Finset.prod_eq_zero (mem_univ i) hzero.symm] at hw
  exact (lt_irrefl _ hw)

/-- The soundness target needed by the actual XOR sampler. -/
theorem exists_xor_repetition (M : ℕ) (g : ℚ) (r η : ℝ)
    (hM : 0 < M) (hg : 0 < (g : ℝ)) (hr : 0 < r) (hr1 : r < 1) (hη : 0 < η) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B],
        Nonempty A → Nonempty B → ∀ G : Game X Y A B,
        Fintype.card A * Fintype.card B ≤ M →
        (g : ℝ) ≤ 1 - entangledValue G →
        entangledValue (G.repeat k) ≤ (1 - r ^ 2) * η ^ 2 :=
  exists_constant_repetition M g ((1 - r ^ 2) * η ^ 2) hM hg
    (mul_pos (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1.le)]) (sq_pos_of_pos hη))

#print axioms exists_xor_repetition
#print axioms repeat_projection
#print axioms repeated_perfect_labels

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORRepetition
