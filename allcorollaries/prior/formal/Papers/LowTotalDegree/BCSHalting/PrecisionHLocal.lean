module

public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnLocal
public import Papers.LowTotalDegree.BCSHalting.PrecisionSetupInterface
import Mathlib.Tactic

/-! The actual growing conjugation tests have a uniform local H-SOS
slack. The signed sum pays once per tested pair of a top word and an H
generator, regardless of the number and ranks of selected blocks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHLocal

open Matrix Finset MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionFiniteCompiler PrecisionCompiledConsequences PrecisionConjugationTests
open PrecisionSetupInterface PrecisionTripleBudget PrecisionTransvectionLists
open PrecisionColumnLocal MatrixRationalSOSSearch PrimitiveGaussianCodes
open UniformWordProjections UniformWordMatrix BlockDiagonalEnergy BlockPolarDefect
open BaseRestrictionGap BaseNormalClosureCertificate CornerWordLocalEnvelope LocalizeSuprema
open SlofstraSixRows MatrixSOSEffectiveCertificate
open HaltingGroupWitness (Word value value_append value_wordInverse value_cons value_nil)
open FourRelatorCompiler (Generator)
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {m Y : Type} [Fintype m] [DecidableEq m] [Fintype Y]
local notation "M" => Matrix m m ℂ

abbrev Pair {n : ℕ} (s : Setup n) := Fin s.top.length × HLetter (n + 1)

def measuredH {n : ℕ} (U : Letter (n + 1) → unitary M)
    (j : Fin (hGenerators (n + 1)).length) : unitary M :=
  value U (relabel (hLabel (n + 1)) ((hGenerators (n + 1)).get j))

def measuredTarget {n : ℕ} (U : Letter (n + 1) → unitary M)
    (g : Word (PLetter (n + 1))) (j : HLetter (n + 1)) : unitary M :=
  value U (target (n + 1) g j)

theorem measured_target_eq {n : ℕ} (U : Letter (n + 1) → unitary M)
    (g : Word (PLetter (n + 1))) (j : HLetter (n + 1)) :
    measuredTarget U g j = measured n U g * U (hLabel (n + 1) j) * (measured n U g)⁻¹ := by
  unfold measuredTarget target measured
  simp only [value_append, value_wordInverse, value_cons, value_nil, Bool.false_eq_true,
    ite_false, mul_one, mul_assoc]

theorem pair_card (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator) :
    Fintype.card (Pair (setup n k f w)) = (setup n k f w).h.length := by
  rw [Fintype.card_prod, Fintype.card_fin]
  change (setup n k f w).top.length * Fintype.card (HLetter (n + 1)) =
    (hRequests (n + 1) (setup n k f w).top).length
  generalize (setup n k f w).top = L
  induction L with
  | nil => simp [hRequests]
  | cons g L ih =>
    change (L.length + 1) * _ =
      (((Encodable.sortedUniv (HLetter (n + 1))).map (conjugateWord (n + 1) g)) ++
        hRequests (n + 1) L).length
    rw [List.length_append, List.length_map, Encodable.length_sortedUniv, ← ih, Nat.add_mul,
      one_mul, Nat.add_comm]

theorem target_check (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)
    (p : Pair (setup n k f w)) :
    conjugationTest (n + 1) ((setup n k f w).top.get p.1) p.2 ∈
      (setup n k f w).directChecks := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr
    ⟨_, List.get_mem .., List.mem_map.mpr ⟨p.2, by simp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
-- Keep the dependent setup opaque while matching its actual measured word.
theorem target_bound {n k : ℕ} (hk : 0 < k) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) (h : Bounds n)
    (U : Letter (n + 1) → unitary M) (hU : Passes hk (setup n k f w) h U)
    (p : Pair (setup n k f w)) (X : M)
    (hX₁ : (1 - Xᴴ * X).PosSemidef) (hX₂ : (1 - X * Xᴴ).PosSemidef) :
    ‖derivative (measuredTarget U ((setup n k f w).top.get p.1) p.2 : M) X‖ ^ 2 ≤
      (ratValue h.Cₕ : ℝ) * (∑ j, ‖derivative (measuredH U j : M) X‖ ^ 2) +
        9 * (PrecisionListBudget.slack k (count (setup n k f w)) : ℝ) := by
  let s := setup n k f w
  let g := s.top.get p.1
  let r := conjugateWord (n + 1) g p.2
  let T := measuredTarget U g p.2
  let V := value U (relabel (hLabel (n + 1)) r)
  have hcheck : conjugationTest (n + 1) g p.2 ∈ (output hk s h).1 :=
    List.mem_append_left _ (target_check n k f w p)
  have htested := hU _ hcheck
  rw [conjugationTest, value_append, value_wordInverse] at htested
  change hsDistance (T * V⁻¹) 1 ≤ _ at htested
  rw [hs_mul_inv_one] at htested
  have hclose : hsDistance T V ≤ (PrecisionListBudget.slack k (count s) : ℝ) :=
    htested.trans (Rat.cast_le.mpr (PrecisionSetupInterface.output_le_slack hk s h))
  have herr := commutator_squared_perturbation T V X hX₁ hX₂
  have hsos := h_bound hk s h U hU X hX₁ hX₂ r
    (h_conjugate n k f w g (List.get_mem ..) p.2)
  change commutatorNorm V X ^ 2 ≤
    (ratValue h.Cₕ : ℝ) * (∑ j, commutatorNorm (measuredH U j) X ^ 2) + _ at hsos
  have heq (R : unitary M) : ‖derivative (R : M) X‖ = commutatorNorm R X :=
    norm_derivative (R : M) X
  simp only [heq] at herr ⊢
  linarith only [(abs_le.mp herr).2, hsos, hclose]

def localErr {n : ℕ} (U : Letter (n + 1) → unitary M) (C : ℝ)
    (g : Word (PLetter (n + 1))) (j : HLetter (n + 1)) (X : M) : ℝ :=
  ‖derivative (measuredTarget U g j : M) X‖ ^ 2 -
    C * (∑ t, ‖derivative (measuredH U t : M) X‖ ^ 2)

set_option maxHeartbeats 1100000 in
-- Avoid unfolding the finite setup while elaborating the signed-family inequality.
private theorem signed_error_bound {n k : ℕ} (hk : 0 < k) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) (h : Bounds n)
    (U : Letter (n + 1) → unitary M) (hU : Passes hk (setup n k f w) h U)
    {q : Y → M} (hq : Partition q)
    (r : Y → Pair (setup n k f w)) (X : ∀ y, Test (q y)) :
    (∑ y, localErr U (ratValue h.Cₕ) ((setup n k f w).top.get (r y).1) (r y).2
      (X y).val) ≤ 9 / (k : ℝ) := by
  let s := setup n k f w
  have H := arbitrary_corner_words hq
    (fun t : Pair s => (measuredTarget U (s.top.get t.1) t.2 : M))
    (fun j => (measuredH U j : M)) (ratValue h.Cₕ : ℝ)
    (9 * (PrecisionListBudget.slack k (count s) : ℝ))
    (target_bound hk f w h U hU) r (fun y => (X y).val)
    (fun y => (X y).left) (fun y => (X y).right) (fun y => (X y).gram) (fun y => (X y).cogram)
  have hcount : s.h.length ≤ count s := by unfold count; omega
  have hslack := PrecisionWorstWords.slack_word_count_bound k (count s) s.h.length hk hcount
  rw [pair_card n k f w] at H
  simp only [localErr, sum_sub_distrib, ← mul_sum, Finset.sum_comm (s := univ) (t := univ)
    (f := fun (y : Y) j => ‖derivative (measuredH U j : M) (X y).val‖ ^ 2)]
  apply (sub_le_iff_le_add).2
  refine H.trans ?_
  rw [add_comm (9 / (k : ℝ))]
  apply add_le_add_right
  change (s.h.length : ℝ) * (9 * (PrecisionListBudget.slack k (count s) : ℝ)) ≤ 9 / (k : ℝ)
  simpa only [div_eq_mul_inv, one_mul, mul_left_comm (s.h.length : ℝ) 9] using
    mul_le_mul_of_nonneg_left hslack (by norm_num : (0 : ℝ) ≤ 9)

theorem exists_local_slack [Nonempty m] {n k : ℕ} (hk : 0 < k)
    (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator) (h : Bounds n)
    (U : Letter (n + 1) → unitary M) (hU : Passes hk (setup n k f w) h U)
    {q : Y → M} (hq : Partition q) (hpos : ∀ y, 0 < mass (q y)) :
    ∃ ρ : Y → ℝ, (∀ y, 0 ≤ ρ y) ∧ (∑ y, mass (q y) * ρ y) ≤ 9 / (k : ℝ) ∧
      ∀ y g, g ∈ (setup n k f w).top → ∀ j X, localErr U (ratValue h.Cₕ) g j
        (X : Test (q y)).val ≤ mass (q y) * ρ y := by
  let s := setup n k f w
  let v0 : Pair s := (⟨0, List.length_pos_iff.mpr (PrecisionWorstWords.top_nonempty n k f w)⟩,
    .inr (.inr 0))
  let V (y : Y) := Pair s × Test (q y)
  let z (y : Y) : V y := (v0, Test.zero (hq.pos y))
  let (y : Y) : Nonempty (V y) := ⟨z y⟩
  let E (y : Y) (v : V y) : ℝ :=
    localErr U (ratValue h.Cₕ) (s.top.get v.1.1) v.1.2 v.2.val
  have hz (y : Y) : E y (z y) = 0 := by simp [E, z, Test.zero, localErr]
  have hbound (x : ∀ y, V y) : (∑ y, E y (x y)) ≤ 9 / (k : ℝ) :=
    signed_error_bound hk f w h U hU hq (fun y => (x y).1) (fun y => (x y).2)
  have hbd (y : Y) : BddAbove (Set.range (E y)) :=
    bounded_from_global V E z hz _ hbound y
  let e (y : Y) := sSup (Set.range (E y))
  have he (y : Y) : 0 ≤ e y := (hz y).symm.le.trans
    (le_csSup (hbd y) (Set.mem_range_self (z y)))
  have het : (∑ y, e y) ≤ 9 / (k : ℝ) := by
    simpa only [one_mul] using weighted_sup_le V (fun _ => 1) (fun _ => zero_le_one)
      E hbd _ (fun x => by simpa only [one_mul] using hbound x)
  let ρ (y : Y) := e y / mass (q y)
  have hρ (y : Y) : mass (q y) * ρ y = e y := by
    dsimp only [ρ]
    field_simp [(hpos y).ne']
  refine ⟨ρ, fun y => div_nonneg (he y) (hpos y).le, ?_, ?_⟩
  · simpa only [hρ] using het
  · intro y g hg j X
    obtain ⟨t, ht⟩ := List.mem_iff_get.mp hg
    rw [hρ, ← ht]
    exact le_csSup (hbd y) (Set.mem_range_self ((t, j), X))

end Papers.LowTotalDegree.BCSHalting.PrecisionHLocal
