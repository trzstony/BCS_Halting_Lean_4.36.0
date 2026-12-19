module

public import Papers.LowTotalDegree.BCSHalting.EJPrecisionVerifier
public import Papers.LowTotalDegree.BCSHalting.PrecisionSetupInterface
public import Papers.LowTotalDegree.BCSHalting.TracialGrowingTests
public import Papers.LowTotalDegree.BCSHalting.TracialIndexReindex
import Mathlib.Tactic

/-! The exact starting point of the §6 contradiction: failure of an input-
uniform cutoff supplies one dimension-indexed sequence of passing tuples,
with vanishing tolerance independently of support size, and a surviving
marked word in the ambient tracial quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCountersequence

open Turing Filter MatrixMachineWitness MatrixRationalSOSSearch
open PrecisionFiniteCompiler PrecisionMachineChecks PrecisionFixedVerifier
open PrecisionTupleObstruction PrecisionCompiledConsequences PrecisionSetupInterface
open PrecisionCanonicalWords TracialIndexReindex TracialUnitaryQuotient
open TracialGrowingTests SlofstraSixRows MatrixSOSEffectiveCertificate
open HaltingGroupWitness (Word value value_append wordInverse value_wordInverse)
open BaseRestrictionGap (U)
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

theorem map_word {I G H : Type} [Group G] [Group H] (φ : G →* H) (U₀ : I → G)
    (w : Word I) : φ (value U₀ w) = value (φ ∘ U₀) w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    cases b <;> simp [ih]

theorem word_distance_reindex {m m' I : Type} [Fintype m] [DecidableEq m]
    [Fintype m'] [DecidableEq m'] (e : m ≃ m') (U₀ : I → U m) (w : Word I) :
    hsDistance (value (unitaryReindex e ∘ U₀) w) 1 = hsDistance (value U₀ w) 1 := by
  rw [← map_word, ← map_one (unitaryReindex e), hsDistance_reindex]

theorem tuple_reindex {m m' : Type} [Fintype m] [DecidableEq m]
    [Fintype m'] [DecidableEq m'] (e : m ≃ m') {n k : ℕ} {hk : 0 < k}
    {h : Bounds n} {M : TM0.Machine Γ Λ} {u : List Γ} {U₀ : Letter (n + 1) → U m}
    (hU : TuplePasses n k hk h M u U₀) :
    TuplePasses n k hk h M u (unitaryReindex e ∘ U₀) := by
  constructor
  · intro w hw
    rw [word_distance_reindex]
    exact hU.1 w hw
  · intro j
    rw [word_distance_reindex]
    exact hU.2 j

structure Counterexample (n : ℕ) (h : Bounds n) (M : TM0.Machine Γ Λ) where
  k : ℕ
  hk : 0 < k
  input : List Γ
  nonhalting : ¬ (TM0.eval M input).Dom
  dim : ℕ
  dim_pos : 0 < dim
  unitary : Letter (n + 1) → U (Fin dim)
  passes : TuplePasses n k hk h M input unitary
  mark : 1 / 2 ≤ hsDistance (value unitary (markedWord (n + 1))) 1

theorem counterexample_at (n : ℕ) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (hn : ¬ UniformCutoff n h M) (i : ℕ) :
    ∃ a : Counterexample n h M, i + 4 ≤ a.k := by
  classical
  by_contra! hn'
  apply hn
  refine ⟨i + 4, ?_⟩
  intro k hk₀ hk u hu m _ _ _ U₀ hU
  by_contra! hmark
  let e := Fintype.equivFin m
  let a : Counterexample n h M :=
    ⟨k, hk, u, hu, Fintype.card m, Fintype.card_pos, unitaryReindex e ∘ U₀,
      tuple_reindex e hU, (word_distance_reindex e U₀ _).symm ▸ hmark⟩
  exact (not_lt_of_ge hk₀) (hn' a)

def countersequence (n : ℕ) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (hNo : ¬ UniformCutoff n h M) (i : ℕ) : Counterexample n h M :=
  Classical.choose (counterexample_at n h M hNo i)

theorem countersequence_grows (n : ℕ) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (hNo : ¬ UniformCutoff n h M) (i : ℕ) :
    i + 4 ≤ (countersequence n h M hNo i).k :=
  Classical.choose_spec (counterexample_at n h M hNo i)

variable {n : ℕ} {h : Bounds n} {M : TM0.Machine Γ Λ}

def error (a : Counterexample n h M) : ℝ :=
  (machineOutput n a.k a.hk h M a.input).2

theorem error_pos (a : Counterexample n h M) : 0 < error a := by
  unfold error
  exact_mod_cast tolerance_pos n a.k a.hk h M a.input

theorem error_le_inv_sq (a : Counterexample n h M) : error a ≤ 1 / (a.k : ℝ) ^ 2 := by
  have hb : error a ≤
      (PrecisionListBudget.slack a.k (count (machineSetup n a.k M a.input)) : ℝ) := by
    unfold error
    exact_mod_cast output_le_slack a.hk (machineSetup n a.k M a.input) h
  apply hb.trans
  simp only [PrecisionListBudget.slack, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_add, Rat.cast_natCast]
  have hk : 0 < (a.k : ℝ) := by exact_mod_cast a.hk
  apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hk)
  calc
    (a.k : ℝ) ^ 2 = (a.k : ℝ) ^ 2 * 1 := (mul_one _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hcount : 0 ≤ (count (machineSetup n a.k M a.input) : ℝ) := by positivity
      exact one_le_pow₀ (by linarith only [hcount])

theorem error_tendsto {l : Filter ℕ} (a : ℕ → Counterexample n h M)
    (hk : Tendsto (fun i => (a i).k) l atTop) :
    Tendsto (fun i => error (a i)) l (𝓝 0) := by
  have hR : Tendsto (fun i => ((a i).k : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hk
  have hi := (tendsto_inv_atTop_zero.comp hR).pow 2
  simp only [zero_pow (by decide : 2 ≠ 0), Function.comp_def, ← one_div] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun i => (error_pos (a i)).le) (fun i => by
      simpa only [div_pow, one_pow] using error_le_inv_sq (a i))

theorem countersequence_tendsto (n : ℕ) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (hNo : ¬ UniformCutoff n h M) :
    Tendsto (fun i => (countersequence n h M hNo i).k) (precisionUltrafilter : Filter ℕ) atTop := by
  apply (tendsto_atTop_mono (fun i => ?_) tendsto_id).mono_left precisionUltrafilter_le
  exact (Nat.le_add_right i 4).trans (countersequence_grows n h M hNo i)

theorem true_word_test (a : Counterexample n h M) (w : Word (Letter (n + 1)))
    (hLen : w.length ≤ a.k) (hw : actual (n + 1) w = 1) :
    hsDistance (value a.unitary w) 1 ≤ error a := by
  apply a.passes.1
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  exact (ExecutableTrueIdentities.mem_trueIdentities (n + 1) a.k w).2 ⟨hLen, hw⟩

theorem true_word_tendsto {l : Filter ℕ} (a : ℕ → Counterexample n h M)
    (hk : Tendsto (fun i => (a i).k) l atTop) (w : Word (Letter (n + 1)))
    (hw : actual (n + 1) w = 1) :
    Tendsto (fun i => hsDistance (value (a i).unitary w) 1) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (error_tendsto a hk)
    (Eventually.of_forall fun _ => distance_nonneg _ _)
    ((hk.eventually_ge_atTop w.length).mono fun i hi => true_word_test (a i) w hi hw)

theorem kill_tendsto {l : Filter ℕ} (a : ℕ → Counterexample n h M)
    (hk : Tendsto (fun i => (a i).k) l atTop) (j : Fin 4) :
    Tendsto (fun i => hsDistance (value (a i).unitary
      (killWord (n + 1) (TableauPeriodicAlgebra.equationsOf M (a i).input j))) 1) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (error_tendsto a hk)
    (fun _ => distance_nonneg _ _) (fun i => (a i).passes.2 j)

theorem mark_survives {l : Filter ℕ} [NeBot l] (a : ℕ → Counterexample n h M) :
    q l (fun i => (a i).dim) (fun i => value (a i).unitary (markedWord (n + 1))) ≠ 1 :=
  survives l _ _ (by norm_num : (0 : ℝ) < 1 / 2)
    (Eventually.of_forall fun i => (a i).mark)

end Papers.LowTotalDegree.BCSHalting.PrecisionCountersequence
