module

public import Papers.LowTotalDegree.RevisedTensor.BornBridge
public import Papers.LowTotalDegree.BCSHalting.SharpLinearTable
public import Papers.LowTotalDegree.ExtendedBlockPreparation
import Mathlib.Tactic

/-! The revised table estimate and classical relabeling on Bob's original space. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor TracialSignDecoding Cslib.PCP Cslib.Quantum
open StrategyMatrix FilterIteration EndToEnd
open scoped ComplexOrder

variable {X A N H : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H]

omit [DecidableEq A] in
open scoped Classical in
theorem query_tag_invariant {I : Type} [Fintype I]
    {μ : Finset X → ℝ} (tag : Finset X → (X → A) → X → A)
    (B : Finset X → POVM (X → A) N) (Z : Matrix N H ℂ) (K : X → POVM I H)
    (a : X → I → A) (htag : ∀ s, μ s ≠ 0 → ∀ g, (B s).effect g ≠ 0 → tag s g = g) :
    (∑ j : Finset X × X, queryWeight μ j *
        pr (Dilation.hs Z) (B j.1) (K j.2) (fun g i => tag j.1 g j.2 ≠ a j.2 i)) =
      ∑ j : Finset X × X, queryWeight μ j *
        pr (Dilation.hs Z) (B j.1) (K j.2) (fun g i => g j.2 ≠ a j.2 i) := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hb : μ j.1 = 0
  · simp [queryWeight, hb]
  congr 1
  simp only [pr_trace, coeff_hs]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : (B j.1).effect g = 0
  · simp [hg]
  · rw [htag j.1 hb g hg]

omit [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] in
private theorem word_sum_transport {V : Type} [AddCommMonoid V] (F : (X → A) → V)
    {i j : Fintype (X → A)} : (∑ w ∈ i.elems, F w) = ∑ w ∈ j.elems, F w := by
  rw [show i = j from Subsingleton.elim _ _]

set_option maxHeartbeats 600000 in
-- The trace bounds are transported back to the original tagged game experiments.
open scoped Classical in
theorem sharp_tagged_table_prediction [Nonempty A]
    {μ : Finset X → ℝ} (hpair : IsPairLaw μ)
    (tag : Finset X → (X → A) → X → A)
    (hlocal : ∀ s, μ s ≠ 0 → ∀ z ∈ s, ∀ g k, tag s g z ≠ tag s k z →
      ((s.filter fun x => tag s g x = tag s k x).card : ℝ) ≤ ((s.card : ℝ) - 1) / 2)
    (Z : Matrix N H ℂ) (hZ : (Zᴴ * Z).trace.re = 1)
    (Alice : Finset X → POVM (X → A) N) (Bob : X → POVM A H)
    (htag : ∀ s, μ s ≠ 0 → ∀ g, (Alice s).effect g ≠ 0 → tag s g = g) :
    ∃ P : POVM (X → A) H,
      (∑ j : Finset X × X, queryWeight μ j *
        pr (Dilation.hs Z) (Alice j.1) P (fun g w => g j.2 ≠ w j.2)) ≤
      (2 : ℝ) ^ 122 * ∑ j : Finset X × X, queryWeight μ j *
        pr (Dilation.hs Z) (Alice j.1) (Bob j.2) (fun g a => g j.2 ≠ a) := by
  classical
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by have := hpair.two_le_card; omega)
  let l := fromDistinctPairs hpair
  let f (s : Finset X) (x : X) (g : X → A) := tag s g x
  let B := fun s => (Alice s).effect
  let K := fun x => (transposePOVM (Bob x)).effect
  have hp (x) : 0 < l.point x := by
    change 0 < 1 / (Fintype.card X : ℝ)
    positivity
  have hB (s) : Comparison.IsPOVM (B s) := ⟨(Alice s).posSemidef, (Alice s).sum_effect⟩
  have hK (x) : Comparison.IsPOVM (K x) :=
    ⟨(transposePOVM (Bob x)).posSemidef, (transposePOVM (Bob x)).sum_effect⟩
  have hc : l.HasCollision f := by
    apply fromDistinctPairs_collision hpair f
    intro s hs z hz g k hne
    convert hlocal s hs z hz g k hne using 2
    congr 1
    ext x
    simp only [mem_filter, f]
  obtain ⟨T, hT, ht⟩ := sharp_rect_linear_table_prediction l f B
    (fun s => povm_decidable_transport _ (hB s)) hc _ K
    (averagedEffect_povm l f B (fun s => povm_decidable_transport _ (hB s)) hp)
    (fun x => povm_decidable_transport _ (hK x))
    (averagedEffect_rule l f B hp) Z hZ
  have hT₀ : Comparison.IsPOVM T := povm_decidable_transport T hT
  have hTable := tableError_eq l f B hB hp Z T hT₀ (fun w => w)
  have hPoint := pointError_eq l f B hB hp Z K hK
  have hTloss : blockError l f B Z (fun _ => T) (fun x w => w x) ≤
      ((2 : ℝ) ^ 122) * blockError l f B Z K (fun _ a => a) := by
    rw [hTable, hZ, hPoint]
    refine (le_of_eq ?_).trans ht
    exact congrArg (1 - ·) (word_sum_transport _)
  let P : POVM (X → A) H := transposePOVM ⟨T, hT₀.1, hT₀.2⟩
  have hP : (transposePOVM P).effect = T := by
    funext w
    exact transpose_transpose _
  have hl := blockError_pr hpair tag Alice Z (fun _ => P) (fun x w => w x)
  have hr := blockError_pr hpair tag Alice Z Bob (fun _ a => a)
  change blockError l f B Z (fun _ => (transposePOVM P).effect) (fun x w => w x) = _ at hl
  rw [hP] at hl
  rw [query_tag_invariant tag Alice Z (fun _ => P) (fun x w => w x) htag] at hl
  rw [query_tag_invariant tag Alice Z Bob (fun _ a => a) htag] at hr
  exact ⟨P, by rw [← hl, ← hr]; exact hTloss⟩

set_option maxHeartbeats 600000 in
-- Apply the revised linear bound and relabel the resulting physical table measurement.
open scoped Classical in
theorem sharp_decoded_predictor {code : Finset (X → A)} {allowed : Finset X → (X → A) → Prop}
    {μ : Finset X → ℝ} {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (Z : Matrix N H ℂ) (hZ : (Zᴴ * Z).trace.re = 1)
    (Alice : Finset X → POVM (X → A) N) (Bob : X → POVM A H)
    (hLegal : ∀ s, μ s ≠ 0 → ∀ g, ¬allowed s g → (Alice s).effect g = 0) :
    ∃ W : POVM {w // w ∈ code} H,
      (∑ j : Finset X × X, queryWeight μ j *
        pr (Dilation.hs Z) (Alice j.1) W (fun g w => g j.2 ≠ w.1 j.2)) ≤
      ((1 + R) * ((2 : ℝ) ^ 122)) * ∑ j : Finset X × X, queryWeight μ j *
        pr (Dilation.hs Z) (Alice j.1) (Bob j.2) (fun g a => g j.2 ≠ a) := by
  classical
  let w₀ := h.nonempty.choose
  have hw₀ : w₀ ∈ code := h.nonempty.choose_spec
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by have := h.pair.two_le_card; omega)
  let _ : Nonempty A := ⟨w₀ (Classical.choice ‹Nonempty X›)⟩
  let tag (s : Finset X) (g : X → A) := if allowed s g then g else w₀
  have htag (s) (hb : μ s ≠ 0) (g) : allowed s (tag s g) := by
    by_cases hg : allowed s g
    · simp [tag, hg]
    · simpa [tag, hg] using h.containsCode s hb _ hw₀
  have htag' (s) (hb : μ s ≠ 0) (g) (hg : (Alice s).effect g ≠ 0) : tag s g = g := by
    have he : allowed s g := not_not.mp fun hn => hg (hLegal s hb g hn)
    simp [tag, he]
  let l := fromDistinctPairs h.pair
  let f (s : Finset X) (x : X) (g : X → A) := tag s g x
  let B := fun s => (Alice s).effect
  let K := fun x => (transposePOVM (Bob x)).effect
  have hp (x) : 0 < l.point x := by
    change 0 < 1 / (Fintype.card X : ℝ)
    positivity
  have hB (s) : Comparison.IsPOVM (B s) := ⟨(Alice s).posSemidef, (Alice s).sum_effect⟩
  have hK (x) : Comparison.IsPOVM (K x) :=
    ⟨(transposePOVM (Bob x)).posSemidef, (transposePOVM (Bob x)).sum_effect⟩
  have hc : l.HasCollision f := by
    apply fromDistinctPairs_collision h.pair f
    intro s hb z hz g k hk
    have hs : (0 : ℝ) ≤ (s.card : ℝ) - 1 := by
      have := h.pair.two_le_of_ne_zero s hb
      exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ s.card by omega))
    have hbnd : χ * ((s.card : ℝ) - 1) ≤ ((s.card : ℝ) - 1) / 2 := by
      calc
        _ ≤ (1 / 2 : ℝ) * ((s.card : ℝ) - 1) := mul_le_mul_of_nonneg_right h.chi_le hs
        _ = _ := by ring
    have ha := h.agree s hb _ _ (htag s hb g) (htag s hb k) ⟨z, hz, hk⟩
    convert ha.trans hbnd using 1
    congr 2
    ext x
    simp only [mem_filter, f]
  obtain ⟨T, hT, ht⟩ := sharp_rect_linear_table_prediction l f B
    (fun s => povm_decidable_transport _ (hB s)) hc _ K
    (averagedEffect_povm l f B (fun s => povm_decidable_transport _ (hB s)) hp)
    (fun x => povm_decidable_transport _ (hK x))
    (averagedEffect_rule l f B hp) Z hZ
  have hT₀ : Comparison.IsPOVM T := povm_decidable_transport T hT
  have hTable := tableError_eq l f B hB hp Z T hT₀ (fun w => w)
  have hPoint := pointError_eq l f B hB hp Z K hK
  have hTloss : blockError l f B Z (fun _ => T) (fun x w => w x) ≤
      ((2 : ℝ) ^ 122) * blockError l f B Z K (fun _ a => a) := by
    rw [hTable, hZ, hPoint]
    refine (le_of_eq ?_).trans ht
    exact congrArg (1 - ·) (word_sum_transport _)
  let mass s w g := (Zᴴ * B s g * Z * T w).trace.re
  let prior w := (Zᴴ * Z * T w).trace.re
  have hm s w g : 0 ≤ mass s w g :=
    Comparison.re_trace_mul_nonneg (((hB s).1 g).conjTranspose_mul_mul_same Z) (hT.1 w)
  have hr w : 0 ≤ prior w :=
    Comparison.re_trace_mul_nonneg (Matrix.posSemidef_conjTranspose_mul_self Z) (hT.1 w)
  have hmp s w : ∑ g, mass s w g = prior w := mass_marginal B hB Z s (T w)
  have hClass (g : Finset X → X → A) (a : X → A) :
      ∃ p : {p // p ∈ code}, wordDist univ p.1 a ≤
        R * ∑ s, μ s * wordDist s a (tag s (g s)) := by
    obtain ⟨p, hp, he⟩ := h.classical (fun s => tag s (g s)) (fun s hb => htag s hb (g s)) a
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [wordDist_card, card_univ]
    simp_rw [wordDist_card]
    simpa only [ne_comm] using he
  obtain ⟨relabel, hrelabel⟩ := classical_relabel h.pair mass hm prior hr hmp tag
    (fun (p : {p // p ∈ code}) => p.1) (fun w => w) (by linarith [h.one_le_R]) hClass
  let T₁ : POVM (X → A) H := transposePOVM ⟨T, hT₀.1, hT₀.2⟩
  let W := mapOutcome relabel T₁
  refine ⟨W, ?_⟩
  simp_rw [W, pr_mapOutcome_right]
  have he : (transposePOVM T₁).effect = T := by
    funext w
    exact transpose_transpose _
  have hBorn (a : (X → A) → X → A) :
      blockError l f B Z (fun _ => T) (fun x i => a i x) =
        ∑ j : Finset X × X, queryWeight μ j *
          pr (Dilation.hs Z) (Alice j.1) T₁ (fun g i => g j.2 ≠ a i j.2) := by
    have hv := blockError_pr h.pair tag Alice Z (fun _ => T₁) (fun x i => a i x)
    rw [query_tag_invariant tag Alice Z (fun _ => T₁) (fun x i => a i x) htag'] at hv
    change blockError l f B Z (fun _ => (transposePOVM T₁).effect) (fun x i => a i x) = _ at hv
    rw [he] at hv
    exact hv
  have hb := blockError_pr h.pair tag Alice Z Bob (fun _ a => a)
  rw [query_tag_invariant tag Alice Z Bob (fun _ a => a) htag'] at hb
  rw [← hBorn (fun i => (relabel i).1), ← hb]
  change wordError μ mass tag (fun i => (relabel i).1) ≤
    (1 + R) * wordError μ mass tag (fun i => i) at hrelabel
  rw [← blockError_wordError h.pair tag B Z T (fun i => (relabel i).1),
    ← blockError_wordError h.pair tag B Z T (fun i => i)] at hrelabel
  exact hrelabel.trans ((mul_le_mul_of_nonneg_left hTloss (by linarith [h.one_le_R])).trans_eq
    (by ring))

end Papers.LowTotalDegree.BCSHalting
