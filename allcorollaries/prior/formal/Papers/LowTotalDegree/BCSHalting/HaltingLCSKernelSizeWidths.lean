module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSizeCounts
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! Logarithmic ordered widths and polynomial legal-answer and dual
cardinalities for the literal final views of the two-layer tester. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler.Chosen

open CVY HaltingLCSCodeView

private theorem tenth_pow_succ_le (a : ℕ) (ha : 20 ≤ a) : (a + 1) ^ 10 ≤ 2 * a ^ 10 := by
  apply le_of_mul_le_mul_left (a := (20 : ℕ) ^ 10) _ (by decide)
  rw [← mul_pow]
  calc
    _ ≤ (21 * a) ^ 10 := Nat.pow_le_pow_left (by omega) _
    _ = 21 ^ 10 * a ^ 10 := mul_pow _ _ _
    _ ≤ (20 ^ 10 * 2) * a ^ 10 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [mul_assoc]

private theorem tenth_pow_le_exp (a : ℕ) : a ^ 10 ≤ 2 ^ (a + 44) := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases ha : 20 ≤ a
    · calc
        _ ≤ 2 * a ^ 10 := tenth_pow_succ_le a ha
        _ ≤ 2 * 2 ^ (a + 44) := Nat.mul_le_mul_left _ ih
        _ = _ := by
          rw [show a + 1 + 44 = (a + 44) + 1 by omega]
          exact (pow_succ' (2 : ℕ) (a + 44)).symm
    · calc
        _ ≤ 20 ^ 10 := Nat.pow_le_pow_left (by omega) _
        _ ≤ 2 ^ 44 := by decide
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem gridLog_tenth (n : ℕ) : gridLog n ^ 10 ≤ 2 ^ 45 * gridSide n := by
  let g := gridLog n
  have htwo : 2 ≤ g := gridLog_ge_two n
  have hpow : 2 ^ (g - 1) ≤ gridSide n :=
    (Nat.pow_pred_clog_lt_self 2 (gridSide_gt n)).le
  calc
    _ ≤ 2 ^ (g + 44) := tenth_pow_le_exp g
    _ = 2 ^ 45 * 2 ^ (g - 1) := by
      rw [← pow_add, show g + 44 = 45 + (g - 1) by omega]
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

abbrev ShortTests {n : ℕ} (C : Submodule Bit (Word n)) :=
  Σ r : Tests n, Tests ((views C).width r)

def shortWidthFactor : ℕ := 2 ^ 126

variable {n : ℕ} (C : Submodule Bit (Word n))

theorem shortWidth_polyloglog (q : ShortTests C) :
    (shortViews C).width q ≤ 2 ^ 31 * (31 + 10 * gridLog n) ^ 10 := by
  change (views ((views C).legal q.1)).width q.2 ≤ _
  exact (width_side_bound _ q.2).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (inner_gridSide_le C q.1) _))

/-- Final ordered lists, including repetitions, have logarithmic length. -/
theorem shortWidth_logarithmic (q : ShortTests C) :
    (shortViews C).width q ≤ shortWidthFactor * gridSide n := by
  let g := gridLog n
  have htwo : 2 ≤ g := gridLog_ge_two n
  have hgs : 31 + 10 * g ≤ 2 ^ 5 * g := by omega
  calc
    _ ≤ 2 ^ 31 * (31 + 10 * g) ^ 10 := shortWidth_polyloglog C q
    _ ≤ 2 ^ 31 * (2 ^ 5 * g) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgs _)
    _ = 2 ^ 81 * g ^ 10 := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    _ ≤ 2 ^ 81 * (2 ^ 45 * gridSide n) := Nat.mul_le_mul_left _ (gridLog_tenth n)
    _ = _ := by rw [← mul_assoc, ← pow_add, shortWidthFactor]

theorem binaryWords_finrank (k : ℕ) : Module.finrank Bit (Word k) = k := by
  simp only [Word, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem shortLegal_finrank_le (q : ShortTests C) :
    Module.finrank Bit ((shortViews C).legal q) ≤ shortWidthFactor * gridSide n := by
  refine (Submodule.finrank_le ((shortViews C).legal q)).trans ?_
  exact (binaryWords_finrank _).le.trans (shortWidth_logarithmic C q)

/-- Polynomially many actual legal answers, irrespective of the
choice of basis used to serialize the answers. -/
theorem shortLegal_card_le (q : ShortTests C) [Fintype ((shortViews C).legal q)] :
    Fintype.card ((shortViews C).legal q) ≤ sizeBase n ^ shortWidthFactor := by
  rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]
  calc
    _ ≤ 2 ^ (gridSide n * shortWidthFactor) := Nat.pow_le_pow_right (by decide)
      (by simpa only [Nat.mul_comm shortWidthFactor] using shortLegal_finrank_le C q)
    _ = (2 ^ gridSide n) ^ shortWidthFactor := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (cvyTwoPowGridSide_le n) _

/-- The Fourier labels of any legal answer space also have polynomial count. -/
theorem shortLegal_dual_card_le (q : ShortTests C)
    [Fintype (Module.Dual Bit ((shortViews C).legal q))] :
    Fintype.card (Module.Dual Bit ((shortViews C).legal q)) ≤ sizeBase n ^ shortWidthFactor := by
  rw [Module.card_eq_pow_finrank (K := Bit), Subspace.dual_finrank_eq, ZMod.card]
  calc
    _ ≤ 2 ^ (gridSide n * shortWidthFactor) := Nat.pow_le_pow_right (by decide)
      (by simpa only [Nat.mul_comm shortWidthFactor] using shortLegal_finrank_le C q)
    _ = (2 ^ gridSide n) ^ shortWidthFactor := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (cvyTwoPowGridSide_le n) _

/-- The raw, hidden slot samples themselves have polynomial support. -/
theorem shortSlots_card_le :
    Fintype.card (Σ q : ShortTests C, Fin ((shortViews C).width q)) ≤
      sizeBase n ^ (3240 + shortWidthFactor) := by
  have h (q : ShortTests C) :
      Fintype.card (Fin ((shortViews C).width q)) ≤ sizeBase n ^ shortWidthFactor := by
    rw [Fintype.card_fin]
    calc
      _ ≤ 2 ^ ((shortViews C).width q) := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (gridSide n * shortWidthFactor) := Nat.pow_le_pow_right (by decide)
        (by simpa only [Nat.mul_comm shortWidthFactor] using shortWidth_logarithmic C q)
      _ = (2 ^ gridSide n) ^ shortWidthFactor := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (cvyTwoPowGridSide_le n) _
  refine (kernelCard_sigma_le _ h).trans ?_
  exact (Nat.mul_le_mul_right _ (shortTests_card_le C)).trans_eq (pow_add _ _ _).symm

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler.Chosen
