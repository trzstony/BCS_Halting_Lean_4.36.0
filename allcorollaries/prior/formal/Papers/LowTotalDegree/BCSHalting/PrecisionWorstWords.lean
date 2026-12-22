module
public import Papers.LowTotalDegree.BCSHalting.PrecisionPolarAction
public import Papers.LowTotalDegree.BCSHalting.UniformWordSigns
import Mathlib.Tactic

/-! For the exact growing list of canonical top words, the compiled
SOS inequalities control the per-block worst commutator. Summing over
blocks pays one precision slack per listed word, regardless of rank. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionWorstWords
open Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionTransvectionLists PrecisionCompiledConsequences
open PrecisionTableAction PrecisionTripleBudget MatrixSOSKazhdanInputs
open MatrixSOSEffectiveCertificate PrimitiveGaussianCodes
open UniformWordProjections UniformWordMatrix UniformWordSigns
open FourRelatorCompiler (Generator)
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {m Y : Type} [Fintype m] [DecidableEq m] [Fintype Y]
local notation "M" => Matrix m m ℂ

theorem slack_word_count_bound (k N L : ℕ) (hk : 0 < k) (hL : L ≤ N) :
    (L : ℝ) * (PrecisionListBudget.slack k N : ℝ) ≤ 1 / (k : ℝ) := by
  apply le_trans _ (PrecisionListBudget.sqrt_slack_budget hk hL)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [PrecisionListBudget.sqrt_slack hk]
  unfold PrecisionListBudget.slack
  push_cast
  rw [← mul_pow]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
  have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hs : (1 : ℝ) ≤ (k : ℝ) * ((N : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hk' hN
  have hh := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (k : ℝ) * ((N : ℝ) + 1) by positivity)
  exact one_div_le_one_div_of_le (zero_lt_one.trans_le hs) (by nlinarith only [hh])

theorem top_nonempty (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator) :
    (setup n k f w).top ≠ [] := by
  have hnil : ([] : HaltingGroupWitness.Word (PLetter (n + 1))) ∈
      products (n + 1) k (setup n k f w).depth :=
    (products_spec _ _ _ _).mpr ⟨[], Nat.zero_le _, by simp, rfl⟩
  have ht : canonicalP (n + 1) [] ∈ (setup n k f w).top :=
    selected_products (n + 1) k _ _ hnil
  exact fun h => List.not_mem_nil (h ▸ ht)

def generatorMeasured {n : ℕ} (U : Letter (n + 1) → unitary M)
    (j : Fin (generators (n + 1)).length) : unitary M :=
  measured n U ((generators (n + 1)).get j)

theorem worst_top_bound [Nonempty m] (n k : ℕ)
    (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)
    (hk : 0 < k) (h : Bounds n) (U : Letter (n + 1) → unitary M)
    (hU : Passes hk (setup n k f w) h U) (q : Y → M) (hq : Partition q) :
    ∃ b : Y → ℝ, (∀ y, 0 ≤ b y) ∧
      (∀ y u, u ∈ (setup n k f w).top →
        ‖(measured n U u : M) * q y - q y * (measured n U u : M)‖ ≤ b y) ∧
      (∑ y, b y ^ 2) / (Fintype.card m : ℝ) ≤
        (ratValue h.Cₚ : ℝ) *
          (∑ j : Fin (generators (n + 1)).length, ∑ y,
            commutatorNorm (generatorMeasured U j) (q y) ^ 2) + 1 / (k : ℝ) := by
  classical
  let L := (setup n k f w).top
  let NV (j : Fin L.length) := measured n U (L.get j)
  let F (j : Fin L.length) := derivative (NV j : M)
  let S (j : Fin (generators (n + 1)).length) := derivative (generatorMeasured U j : M)
  have : Nonempty (Fin L.length) := Fin.pos_iff_nonempty.mp (List.length_pos_iff.mpr
    (top_nonempty n k f w))
  have ht (pick : Y → Fin L.length) (j : Fin L.length) (σ : Y → Bool) :
      ‖F j (selectedSum q pick j σ)‖ ^ 2 ≤
        (ratValue h.Cₚ : ℝ) * (∑ s, ‖S s (selectedSum q pick j σ)‖ ^ 2) +
          (PrecisionListBudget.slack k (count (setup n k f w)) : ℝ) := by
    obtain ⟨hl, hr⟩ := selected_contraction hq pick j σ
    simpa only [F, S, NV, norm_derivative, generatorMeasured, measured, commutatorNorm] using
      p_bound hk (setup n k f w) h U hU (selectedSum q pick j σ) hl hr (L.get j) (List.get_mem ..)
  obtain ⟨pick, hmax, hsum⟩ := exists_maximizing_bound q F S (ratValue h.Cₚ : ℝ)
    (PrecisionListBudget.slack k (count (setup n k f w)) : ℝ) ht
  let b (y : Y) := ‖(NV (pick y) : M) * q y - q y * (NV (pick y) : M)‖
  refine ⟨b, fun y => norm_nonneg _, ?_, ?_⟩
  · intro y u hu
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hu
    have hf := hmax y j
    simp only [F, norm_derivative, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hf
    have hm : 0 < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hf' := (div_le_div_iff_of_pos_right hm).mp hf
    rw [show NV j = measured n U u from congrArg (measured n U) hj] at hf'
    exact (Real.le_sqrt (norm_nonneg _) (sq_nonneg (b y))).mpr hf' |>.trans_eq
      (Real.sqrt_sq (norm_nonneg _))
  · rw [sum_div]
    have hc : L.length ≤ count (setup n k f w) := by
      change (setup n k f w).top.length ≤ count (setup n k f w)
      unfold count
      omega
    have hb := slack_word_count_bound k (count (setup n k f w)) L.length hk hc
    exact (show _ ≤ _ from by
      simpa only [F, S, b, norm_derivative, commutatorNorm, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_fin] using hsum).trans
      (add_le_add le_rfl hb)

end Papers.LowTotalDegree.BCSHalting.PrecisionWorstWords
