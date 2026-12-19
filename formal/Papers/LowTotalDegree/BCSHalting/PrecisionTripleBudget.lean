module
public import Papers.LowTotalDegree.BCSHalting.PrecisionCompiledConsequences
public import Papers.LowTotalDegree.BCSHalting.BaseCertifiedObstruction
public import Papers.LowTotalDegree.BCSHalting.TracialUnitaryQuotient
import Mathlib.Tactic

/-! The actual finite multiplication table consumes at most the aggregate
direct-test error budget, even if the table grows without a size bound. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionTripleBudget
open Matrix Finset MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionCompiledConsequences PrecisionFiniteCompiler PrecisionTransvectionLists
open MatrixRationalSOSSearch ExecutableTrueIdentities SlofstraSixRows
open BaseRestrictionGap BaseNormalClosureCertificate
open HaltingGroupWitness (Word value value_append wordInverse value_wordInverse)
open FourRelatorCompiler (Generator)
open scoped Matrix.Norms.Frobenius
variable {m : Type} [Fintype m] [DecidableEq m]
variable (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)

def triples := multiplicationTriples (n + 1) (setup n k f w).top

abbrev Triple := Fin (triples n k f w).length

theorem triples_le_count :
    (triples n k f w).length ≤ count (setup n k f w) := by
  unfold triples count
  simp only [setup, List.length_append]
  unfold multiplicationTests
  simp only [List.length_map]
  omega

def measured (U : Letter (n + 1) → unitary (Matrix m m ℂ)) :
    Word (PLetter (n + 1)) → unitary (Matrix m m ℂ) :=
  fun u => value U (relabel (pLabel (n + 1)) u)

theorem output_le_slack {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n) :
    (output hk s h).2 ≤ PrecisionListBudget.slack k (count s) := by
  unfold output PrecisionListBudget.tolerance
  exact PrecisionListBudget.fold_min_le _ _

theorem measured_triple (hk : 0 < k) (h : Bounds n)
    (U : Letter (n + 1) → unitary (Matrix m m ℂ))
    (hU : Passes hk (setup n k f w) h U) (r : Triple n k f w) :
    let t := (triples n k f w).get r
    hsDistance (measured n U t.1 * measured n U t.2.1) (measured n U t.2.2) ≤
      ((output hk (setup n k f w) h).2 : ℝ) := by
  let t := (triples n k f w).get r
  have ht : t ∈ triples n k f w := List.get_mem ..
  let z := relabel (pLabel (n + 1)) (t.1 ++ t.2.1 ++ wordInverse t.2.2)
  have hmul : z ∈ multiplicationTests (n + 1) (setup n k f w).top :=
    List.mem_map.mpr ⟨t, ht, rfl⟩
  have hc : z ∈ (setup n k f w).directChecks := by
    simp only [setup, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hmul)))
  have hcheck := hU z (List.mem_append_left _ hc)
  change hsDistance (measured n U t.1 * measured n U t.2.1) (measured n U t.2.2) ≤ _
  rw [← hs_mul_inv_one]
  simpa only [z, measured, value_relabel_tuple, value_append, value_wordInverse] using hcheck

theorem normalized_triple_sum_budget (hk : 0 < k) (h : Bounds n)
    (U : Letter (n + 1) → unitary (Matrix m m ℂ)) (hU : Passes hk (setup n k f w) h U) :
    (∑ r : Triple n k f w, let t := (triples n k f w).get r
      ‖((measured n U t.1 * measured n U t.2.1 : unitary (Matrix m m ℂ)) : Matrix m m ℂ) -
        (measured n U t.2.2 : Matrix m m ℂ)‖ ^ 2) / (Fintype.card m : ℝ) ≤ 1 / (k : ℝ) := by
  let L := (triples n k f w).length
  let N := count (setup n k f w)
  let δ : ℝ := (output hk (setup n k f w) h).2
  have hL : L ≤ N := triples_le_count n k f w
  have hδ : 0 ≤ δ := Rat.cast_nonneg.mpr (output_positive hk (setup n k f w) h).le
  have hs : δ ≤ (PrecisionListBudget.slack k N : ℝ) :=
    Rat.cast_le.mpr (output_le_slack hk (setup n k f w) h)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
  have hs1 : (PrecisionListBudget.slack k N : ℝ) ≤ 1 := by
    unfold PrecisionListBudget.slack
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have hp : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
    simpa only [one_mul, one_pow] using
      mul_le_mul (pow_le_pow_left₀ zero_le_one hk' 2)
        (pow_le_pow_left₀ zero_le_one hp 2) (by positivity) (by positivity)
  have hδ2 : δ ^ 2 ≤ Real.sqrt (PrecisionListBudget.slack k N : ℝ) := by
    have ht : δ ≤ 1 := hs.trans hs1
    have hs0 : 0 ≤ (PrecisionListBudget.slack k N : ℝ) := hδ.trans hs
    apply (show δ ^ 2 ≤ δ by nlinarith [mul_nonneg hδ (sub_nonneg.mpr ht)]).trans
    apply hs.trans
    apply (Real.le_sqrt hs0 hs0).mpr
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  rw [sum_div]
  calc
    _ ≤ ∑ _r : Triple n k f w, δ ^ 2 := by
      apply sum_le_sum
      intro r _
      have ht := pow_le_pow_left₀ (TracialUnitaryQuotient.distance_nonneg _ _)
        (measured_triple n k f w hk h U hU r) 2
      unfold hsDistance at ht
      rw [div_pow, Real.sq_sqrt (by positivity)] at ht
      exact ht
    _ = (L : ℝ) * δ ^ 2 := by simp [L, nsmul_eq_mul]
    _ ≤ (L : ℝ) * Real.sqrt (PrecisionListBudget.slack k N : ℝ) :=
      mul_le_mul_of_nonneg_left hδ2 (by positivity)
    _ ≤ _ := PrecisionListBudget.sqrt_slack_budget hk hL

end Papers.LowTotalDegree.BCSHalting.PrecisionTripleBudget
