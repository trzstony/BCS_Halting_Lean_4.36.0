module

public import Papers.LowTotalDegree.DiagonalSampling
public import Papers.LowTotalDegree.BlockAssembly
public import Papers.LowTotalDegree.MixedBlockEvents
import Mathlib.Tactic

/-! The diagonal-sampling upper bound on the original finite-dimensional strategy. -/

@[expose] public section

namespace Papers.LowTotalDegree.DiagonalSampling

open Finset Matrix EndToEnd StrategyMatrix Cslib.PCP Cslib.Quantum
open scoped ComplexOrder MatrixOrder

section Events

variable {ι κ A B C : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype C]
variable (ψ : EuclideanSpace ℂ (ι × κ))

open scoped Classical in
lemma event_nonneg (M : POVM A ι) (N : POVM B κ) (bad : A → B → Prop) :
    0 ≤ pr ψ M N bad := by
  unfold pr
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  split_ifs
  · exact (M.kronecker N).prob_nonneg ψ (a, b)
  · exact le_rfl

open scoped Classical in
lemma event_le_one (hψ : ‖ψ‖ = 1) (M : POVM A ι) (N : POVM B κ) (bad : A → B → Prop) :
    pr ψ M N bad ≤ 1 := by
  have h : ∑ a, ∑ b, (M.kronecker N).prob ψ (a, b) = 1 := by
    rw [← Fintype.sum_prod_type', (M.kronecker N).sum_prob ψ, hψ, one_pow]
  unfold pr
  rw [← h]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => by
    split_ifs
    · exact le_rfl
    · exact (M.kronecker N).prob_nonneg ψ (a,b)

open scoped Classical in
lemma event_mono (M : POVM A ι) (N : POVM B κ) {bad bad' : A → B → Prop}
    (h : ∀ a b, bad a b → bad' a b) : pr ψ M N bad ≤ pr ψ M N bad' := by
  unfold pr
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases ha : bad a b
  · simp [ha, h a b ha]
  · simp only [ha, ite_false]
    split_ifs <;> first | exact (M.kronecker N).prob_nonneg ψ (a,b) | exact le_rfl

lemma event_zero_left (M : POVM A ι) (N : POVM B κ) {a : A} (h : M.effect a = 0) (b : B) :
    (M.kronecker N).prob ψ (a,b) = 0 := by
  rw [prob_trace, h]
  simp

lemma event_zero_right (M : POVM A ι) (N : POVM B κ) (a : A) {b : B} (h : N.effect b = 0) :
    (M.kronecker N).prob ψ (a,b) = 0 := by
  rw [prob_trace, h]
  simp

/-- Three alternating comparisons on the same bipartite vector, before any question averaging. -/
lemma chain_three (M P : POVM C ι) (N Q : POVM C κ) :
    pr ψ M Q (fun a b => a ≠ b) ≤ 3 * (pr ψ M N (fun a b => a ≠ b) +
      pr ψ P N (fun a b => a ≠ b) + pr ψ P Q (fun a b => a ≠ b)) := by
  have h := rect_chain3 (coeff ψ)
    (M := M.effect) (N := (transposePOVM N).effect)
    (P := P.effect) (Q := (transposePOVM Q).effect)
    ⟨M.posSemidef, M.sum_effect⟩ ⟨(transposePOVM N).posSemidef, (transposePOVM N).sum_effect⟩
    ⟨P.posSemidef, P.sum_effect⟩ ⟨(transposePOVM Q).posSemidef, (transposePOVM Q).sum_effect⟩
  simpa only [rectLoss_eq_pr] using h

end Events

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

local notation "Pt" => (Fin m → F)
local notation "Word" => (Pt → F)

/-- Line and point questions on both players' original spaces and their unchanged unit state. -/
structure Strategy (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ)
    (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  state : EuclideanSpace ℂ (ι × κ)
  norm_state : ‖state‖ = 1
  aliceLine : Finset (Fin m → F) → POVM ((Fin m → F) → F) ι
  bobLine : Finset (Fin m → F) → POVM ((Fin m → F) → F) κ
  alicePoint : (Fin m → F) → POVM F ι
  bobPoint : (Fin m → F) → POVM F κ

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The average loss of the two line/point orientations and of the point/point comparison. -/
noncomputable def Strategy.loss (St : Strategy F m ι κ) : ℝ :=
  (diagAvg (fun S x => pr St.state (St.aliceLine S) (St.bobPoint x) (fun g b => g x ≠ b)) +
    diagAvg (fun S x => pr St.state (St.alicePoint x) (St.bobLine S) (fun a h => a ≠ h x)) +
    avg univ (fun x => pr St.state (St.alicePoint x) (St.bobPoint x) (fun a b => a ≠ b))) / 3

/-- Validity of every line-answer effect on a sampled line (the zero direction is allowed). -/
def Strategy.Legal (St : Strategy F m ι κ) (d : ℕ) : Prop :=
  ∀ x v : Pt, ∀ g : Word, ¬ EndToEnd.Legal (code F m d) (line x v) g →
    (St.aliceLine (line x v)).effect g = 0 ∧ (St.bobLine (line x v)).effect g = 0

/-- The five diagonal experiments of Corollary 5.1 for fixed predictors. -/
def Strategy.ExperimentBounds (St : Strategy F m ι κ) (P : POVM Word ι) (Q : POVM Word κ)
    (K : ℝ) : Prop :=
    pr St.state P Q (fun p q => p ≠ q) ≤ K ∧
    avg univ (fun x => pr St.state P (St.bobPoint x) (fun p b => p x ≠ b)) ≤ K ∧
    avg univ (fun x => pr St.state (St.alicePoint x) Q (fun a q => a ≠ q x)) ≤ K ∧
    diagAvg (fun S _ => pr St.state (St.aliceLine S) Q (fun g q => ∃ z ∈ S, g z ≠ q z)) ≤ K ∧
    diagAvg (fun S _ => pr St.state P (St.bobLine S) (fun p h => ∃ z ∈ S, p z ≠ h z)) ≤ K

/-- The result with one pair of projective global-codeword predictors. -/
def Strategy.FiveBounds (St : Strategy F m ι κ) (d : ℕ) (K : ℝ) : Prop :=
  ∃ (P : POVM Word ι) (Q : POVM Word κ),
    IsProjPOVM P ∧ IsProjPOVM Q ∧ (∀ w ∉ code F m d, P.effect w = 0) ∧
    (∀ w ∉ code F m d, Q.effect w = 0) ∧ St.ExperimentBounds P Q K

lemma blockConstant_nonneg {R : ℝ} (hR : 1 ≤ R) : 0 ≤ blockConstant R := by
  unfold blockConstant boostConstant Tensor.K1
  positivity [accuracyRadius_pos hR]

lemma uniformLineAvg_nonneg {f : Finset Pt → Pt → ℝ} (hf : ∀ S x, 0 ≤ f S x) :
    0 ≤ uniformLineAvg f := by
  unfold uniformLineAvg
  refine sum_nonneg fun S _ => mul_nonneg ?_ (avg_nonneg _ fun x _ => hf S x)
  unfold lineLaw
  split_ifs <;> positivity

/-- Conditional uniform-line error is at most `2m` times the same diagonal orientation error. -/
lemma line_error_from_diagonal (hm : 0 < m) (f : Finset Pt → Pt → ℝ) (hf : ∀ S x, 0 ≤ f S x) :
    uniformLineAvg f ≤ 2 * m * diagAvg f := by
  have hN := (lineLaw_isPairLaw (F := F) (m := m) hm).two_le_card
  have hN' : (2 : ℝ) ≤ Fintype.card Pt := by exact_mod_cast hN
  have hNp : (0 : ℝ) < Fintype.card Pt := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : 1 / 2 ≤ ((univ.erase (0 : Pt)).card : ℝ) / Fintype.card Pt := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega : 1 ≤ Fintype.card Pt)]
    push_cast
    exact (le_div_iff₀ hNp).mpr (by linarith)
  have hc := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hm'.le)
    (uniformLineAvg_nonneg hf)).trans (diagAvg_top_le hm f hf)
  rw [div_div, div_mul_eq_mul_div, one_mul] at hc
  rw [div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))] at hc
  simpa only [mul_comm (diagAvg f)] using hc

/-- Replacing the line/point orientation by the canonical uniform line game uses the original
state and both original measurements literally. -/
lemma uniform_game_loss (St : Strategy F m ι κ) (hm : 0 < m) :
    let H := lineLaw_isPairLaw (F := F) (m := m) hm
    let G := MixedBlock.canonicalGame (Sig := F) H
    let S : QuantumStrategy (Finset Pt) Pt Word F ι κ :=
      ⟨St.state, St.norm_state, St.aliceLine, St.bobPoint⟩
    1 - G.quantumWinProb S = uniformLineAvg
      (fun L x => pr St.state (St.aliceLine L) (St.bobPoint x) (fun g b => g x ≠ b)) := by
  dsimp only
  rw [block_loss_eq (lineLaw_isPairLaw hm) (MixedBlock.canonicalGame_isBlockGame _)]
  unfold uniformLineAvg
  refine sum_congr rfl fun S _ => ?_
  change (∑ x : Pt, _ * pr St.state (St.aliceLine S) (St.bobPoint x) (fun g b => g x ≠ b)) = _
  rw [← sum_subset (subset_univ S) (fun x _ hx => by simp [hx]), avg,
    div_eq_mul_inv (∑ x ∈ S, _) _, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun x hx => by simp only [hx, ite_true, div_eq_mul_inv]; ring

lemma line_indicator (hq : 2 * d + 1 ≤ Fintype.card F) (x v : Pt) (g h : Word)
    (hg : EndToEnd.Legal (code F m d) (line x v) g)
    (hh : EndToEnd.Legal (code F m d) (line x v) h) :
    (if ∃ z ∈ line x v, g z ≠ h z then (1 : ℝ) else 0) ≤
      2 * avg (line x v) (fun y => if g y ≠ h y then (1 : ℝ) else 0) := by
  by_cases he : ∃ z ∈ line x v, g z ≠ h z
  · rw [ite_eq_left he]
    by_cases hv : v = 0
    · subst v
      rw [line_zero] at he ⊢
      obtain ⟨z, hz, hz'⟩ := he
      rw [mem_singleton.mp hz] at hz'
      simp [avg, hz']
    have ha := line_agree_le hv hg hh he
    have hq' : 2 * (((line x v).filter fun y => g y = h y).card) ≤ (line x v).card := by
      rw [card_line hv]
      omega
    have htot : ((line x v).filter fun y => g y = h y).card +
        ((line x v).filter fun y => g y ≠ h y).card = (line x v).card :=
      card_filter_add_card_filter_not (fun y => g y = h y)
    have hh' : (line x v).card ≤ 2 * ((line x v).filter fun y => g y ≠ h y).card := by omega
    have hs : (line x v).Nonempty := ⟨x, mem_line_base x v⟩
    have hp : (0 : ℝ) < (line x v).card := Nat.cast_pos.mpr hs.card_pos
    unfold avg
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← mul_div_assoc, le_div_iff₀ hp, one_mul]
    exact_mod_cast hh'
  · rw [ite_eq_right he]
    exact mul_nonneg (by norm_num) (avg_nonneg _ fun _ _ => by split_ifs <;> norm_num)

open scoped Classical in
/-- On either orientation, legality and uniform evaluation on the selected line bound its
whole-line mismatch probability by twice the averaged evaluation mismatch. -/
lemma line_event_le (hq : 2 * d + 1 ≤ Fintype.card F) (x v : Pt)
    (ψ : EuclideanSpace ℂ (ι × κ)) (M : POVM Word ι) (N : POVM Word κ)
    (hM : ∀ g, M.effect g ≠ 0 → EndToEnd.Legal (code F m d) (line x v) g)
    (hN : ∀ h, N.effect h ≠ 0 → EndToEnd.Legal (code F m d) (line x v) h) :
    pr ψ M N (fun g h => ∃ z ∈ line x v, g z ≠ h z) ≤
      2 * avg (line x v) (fun y => pr ψ M N (fun g h => g y ≠ h y)) := by
  let S := line x v
  let p (g h : Word) := (M.kronecker N).prob ψ (g,h)
  let e (g h : Word) (y : Pt) := if g y ≠ h y then (1 : ℝ) else 0
  have hp (y : Pt) (g h : Word) :
      @ite ℝ (g y ≠ h y) (Classical.propDecidable _) (p g h) 0 = e g h y * p g h := by
    by_cases hh : g y = h y <;> simp [hh, e]
  have hf : avg S (fun y => pr ψ M N (fun g h => g y ≠ h y)) =
      ∑ g, ∑ h, avg S (e g h) * p g h := by
    unfold avg pr
    change (∑ y ∈ S, ∑ g, ∑ h,
      @ite ℝ (g y ≠ h y) (Classical.propDecidable _) (p g h) 0) / S.card = _
    simp only [hp, Finset.sum_div]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    simp only [div_eq_mul_inv, mul_comm (∑ _ ∈ S, _) _]
    rw [← Finset.sum_mul]
    ring
  change _ ≤ 2 * avg S _
  rw [hf]
  unfold pr
  simp only [Finset.mul_sum]
  refine sum_le_sum fun g _ => sum_le_sum fun h _ => ?_
  change @ite ℝ (∃ z ∈ S, g z ≠ h z) (Classical.propDecidable _) (p g h) 0 ≤
    2 * (avg S (e g h) * p g h)
  by_cases hg : M.effect g = 0
  · have hv0 : p g h = 0 := event_zero_left ψ M N hg h
    simp [hv0]
  by_cases hh : N.effect h = 0
  · have hv0 : p g h = 0 := event_zero_right ψ M N g hh
    simp [hv0]
  have hi : @ite ℝ (∃ z ∈ S, g z ≠ h z) (Classical.propDecidable _) (p g h) 0 =
      (if ∃ z ∈ S, g z ≠ h z then 1 else 0) * p g h := by
    split_ifs <;> simp
  rw [hi, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (line_indicator hq x v g h (hM g hg) (hN h hh))
    ((M.kronecker N).prob_nonneg ψ (g,h))

omit [Field F] in
lemma point_eval_le (ψ : EuclideanSpace ℂ (ι × κ)) (P : POVM Word ι) (Q : POVM Word κ) (x : Pt) :
    pr ψ P Q (fun p q => p x ≠ q x) ≤ pr ψ P Q (fun p q => p ≠ q) :=
  event_mono ψ P Q (fun _ _ hx he => hx (congrFun he x))

lemma avg_event_le_one {A : Type*} (s : Finset A) (hs : s.Nonempty) (e : A → ℝ)
    (h : ∀ a, e a ≤ 1) : avg s e ≤ 1 :=
  (avg_mono s (fun a _ => h a)).trans_eq (avg_const hs _)

lemma diagAvg_event_le_one (hm : 0 < m) (e : Finset Pt → Pt → ℝ)
    (h : ∀ S x, e S x ≤ 1) : diagAvg e ≤ 1 :=
  (diagAvg_mono h).trans_eq (diagAvg_const hm _)

/-- For the reverse line, the original Bob point answer gives a single three-edge chain. -/
theorem diagonal_bounds_of_predictors_improved (St : Strategy F m ι κ) (hm : 0 < m)
    (hq : 2 * d + 1 ≤ Fintype.card F) {K δ : ℝ} (hK : 0 ≤ K)
    (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) (P : POVM Word ι) (Q : POVM Word κ)
    (hPc : ∀ w ∉ code F m d, P.effect w = 0) (hQc : ∀ w ∉ code F m d, Q.effect w = 0)
    (hpB' : avg univ (fun x => pr St.state P (St.bobPoint x) (fun p b => p x ≠ b)) ≤
      6 * K * m * δ)
    (hpQ' : pr St.state P Q (fun p q => p ≠ q) ≤ 6 * K * m * δ) :
    St.ExperimentBounds P Q (min 1 ((36 + 72 * K) * m * δ)) := by
  classical
  let gB (S : Finset Pt) (x : Pt) :=
    pr St.state (St.aliceLine S) (St.bobPoint x) (fun g b => g x ≠ b)
  let aH (S : Finset Pt) (x : Pt) :=
    pr St.state (St.alicePoint x) (St.bobLine S) (fun a h => a ≠ h x)
  let aB (x : Pt) := pr St.state (St.alicePoint x) (St.bobPoint x) (fun a b => a ≠ b)
  have hG0 : 0 ≤ diagAvg gB := diagAvg_nonneg fun _ _ => event_nonneg _ _ _ _
  have hH0 : 0 ≤ diagAvg aH := diagAvg_nonneg fun _ _ => event_nonneg _ _ _ _
  have hA0 : 0 ≤ avg univ aB := avg_nonneg _ fun _ _ => event_nonneg _ _ _ _
  change (diagAvg gB + diagAvg aH + avg univ aB) / 3 ≤ δ at hLoss
  have hGB : diagAvg gB ≤ 3 * δ := by linarith
  have hAH : diagAvg aH ≤ 3 * δ := by linarith
  have hAB : avg univ aB ≤ 3 * δ := by linarith
  have hδ : 0 ≤ δ := by linarith
  let L : ℝ := 6 * K * m * δ
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  let pB (x : Pt) := pr St.state P (St.bobPoint x) (fun p b => p x ≠ b)
  let pQ (x : Pt) := pr St.state P Q (fun p q => p x ≠ q x)
  let aQ (x : Pt) := pr St.state (St.alicePoint x) Q (fun a q => a ≠ q x)
  let gQ (S : Finset Pt) (x : Pt) := pr St.state (St.aliceLine S) Q (fun g q => g x ≠ q x)
  let pH (S : Finset Pt) (x : Pt) := pr St.state P (St.bobLine S) (fun p h => p x ≠ h x)
  let Wg (S : Finset Pt) := pr St.state (St.aliceLine S) Q (fun g q => ∃ z ∈ S, g z ≠ q z)
  let Wh (S : Finset Pt) := pr St.state P (St.bobLine S) (fun p h => ∃ z ∈ S, p z ≠ h z)
  have hpB : avg univ pB ≤ L := hpB'
  have hpQ : pr St.state P Q (fun p q => p ≠ q) ≤ L := hpQ'
  have hEval (x : Pt) : pQ x ≤ L := (point_eval_le St.state P Q x).trans hpQ
  have hEval_avg : avg univ pQ ≤ L :=
    (avg_mono _ fun x _ => hEval x).trans_eq (avg_const univ_nonempty _)
  have hac (x : Pt) : aQ x ≤ 3 * (aB x + pB x + pQ x) := by
    have ht := chain_three St.state (St.alicePoint x) (mapOutcome (fun p : Word => p x) P)
      (St.bobPoint x) (mapOutcome (fun q : Word => q x) Q)
    simpa only [pr_mapOutcome, pr_mapOutcome_left, pr_mapOutcome_right, aQ, aB, pB, pQ] using ht
  have haQ : avg univ aQ ≤ 9 * δ + 6 * L := by
    have ht := avg_mono univ fun x _ => hac x
    simp only [avg_scale, avg_add] at ht
    linarith
  have hgc (S : Finset Pt) (x : Pt) : gQ S x ≤ 3 * (gB S x + pB x + pQ x) := by
    have ht := chain_three St.state (mapOutcome (fun g : Word => g x) (St.aliceLine S))
      (mapOutcome (fun p : Word => p x) P) (St.bobPoint x) (mapOutcome (fun q : Word => q x) Q)
    simpa only [pr_mapOutcome, pr_mapOutcome_left, pr_mapOutcome_right, gQ, gB, pB, pQ] using ht
  have hgQ : diagAvg gQ ≤ 9 * δ + 6 * L := by
    have ht := diagAvg_mono hgc
    simp only [diagAvg_scale, diagAvg_add, diagAvg_point hm] at ht
    linarith
  have hhc (S : Finset Pt) (x : Pt) : pH S x ≤ 3 * (pB x + aB x + aH S x) := by
    have ht := chain_three St.state (mapOutcome (fun p : Word => p x) P) (St.alicePoint x)
      (St.bobPoint x) (mapOutcome (fun h : Word => h x) (St.bobLine S))
    simpa only [pr_mapOutcome, pr_mapOutcome_left, pr_mapOutcome_right, pH, pB, aB, aH] using ht
  have hpH : diagAvg pH ≤ 18 * δ + 3 * L := by
    have ht := diagAvg_mono hhc
    simp only [diagAvg_scale, diagAvg_add, diagAvg_point hm, avg_add] at ht
    linarith
  have hWholeG : diagAvg (fun T _ => Wg T) ≤ 2 * diagAvg gQ := by
    apply diagAvg_whole_le
    intro x v
    exact line_event_le hq x v St.state (St.aliceLine (line x v)) Q
      (fun g hg => not_not.mp fun hg' => hg (hLegal x v g hg').1)
      (fun q hq' => ⟨q, not_not.mp fun he => hq' (hQc q he), fun _ _ => rfl⟩)
  have hWholeH : diagAvg (fun T _ => Wh T) ≤ 2 * diagAvg pH := by
    apply diagAvg_whole_le
    intro x v
    exact line_event_le hq x v St.state P (St.bobLine (line x v))
      (fun p hp' => ⟨p, not_not.mp fun he => hp' (hPc p he), fun _ _ => rfl⟩)
      (fun h hh' => not_not.mp fun he => hh' (hLegal x v h he).2)
  have hδm : δ ≤ m * δ := by
    have hmd : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmd hδ
  have hfinal : (36 + 72 * K) * m * δ = 36 * (m * δ) + 12 * L := by
    dsimp only [L]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine le_min (event_le_one St.state St.norm_state _ _ _) ?_
    rw [hfinal]
    linarith
  · refine le_min (avg_event_le_one _ univ_nonempty _ (fun _ => event_le_one St.state
      St.norm_state _ _ _)) ?_
    change avg univ pB ≤ _
    rw [hfinal]
    linarith
  · refine le_min (avg_event_le_one _ univ_nonempty _ (fun _ => event_le_one St.state
      St.norm_state _ _ _)) ?_
    change avg univ aQ ≤ _
    rw [hfinal]
    linarith
  · refine le_min (diagAvg_event_le_one hm _ (fun _ _ => event_le_one St.state
      St.norm_state _ _ _)) ?_
    change diagAvg (fun T _ => Wg T) ≤ _
    rw [hfinal]
    linarith
  · refine le_min (diagAvg_event_le_one hm _ (fun _ _ => event_le_one St.state
      St.norm_state _ _ _)) ?_
    change diagAvg (fun T _ => Wh T) ≤ _
    rw [hfinal]
    linarith

/-- The manuscript comparison bound as a consequence of the shorter chain. -/
theorem diagonal_bounds_of_predictors_const (St : Strategy F m ι κ) (hm : 0 < m)
    (hq : 2 * d + 1 ≤ Fintype.card F) {K δ : ℝ} (hK : 0 ≤ K)
    (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) (P : POVM Word ι) (Q : POVM Word κ)
    (hPc : ∀ w ∉ code F m d, P.effect w = 0) (hQc : ∀ w ∉ code F m d, Q.effect w = 0)
    (hpB' : avg univ (fun x => pr St.state P (St.bobPoint x) (fun p b => p x ≠ b)) ≤
      6 * K * m * δ)
    (hpQ' : pr St.state P Q (fun p q => p ≠ q) ≤ 6 * K * m * δ) :
    St.ExperimentBounds P Q (min 1 ((72 + 252 * K) * m * δ)) := by
  have h := diagonal_bounds_of_predictors_improved St hm hq hK hLegal hLoss P Q hPc hQc hpB' hpQ'
  have hδ : 0 ≤ δ := by
    have hg : 0 ≤ diagAvg (fun S x => pr St.state (St.aliceLine S) (St.bobPoint x)
        (fun g b => g x ≠ b)) := diagAvg_nonneg fun _ _ => event_nonneg _ _ _ _
    have hh : 0 ≤ diagAvg (fun S x => pr St.state (St.alicePoint x) (St.bobLine S)
        (fun a b => a ≠ b x)) := diagAvg_nonneg fun _ _ => event_nonneg _ _ _ _
    have hp : 0 ≤ avg univ (fun x => pr St.state (St.alicePoint x) (St.bobPoint x)
        (fun a b => a ≠ b)) := avg_nonneg _ fun _ _ => event_nonneg _ _ _ _
    unfold Strategy.loss at hLoss
    linarith
  have hc : min 1 ((36 + 72 * K) * m * δ) ≤ min 1 ((72 + 252 * K) * m * δ) := by
    apply min_le_min_left
    gcongr <;> norm_num
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨h₁.trans hc, h₂.trans hc, h₃.trans hc, h₄.trans hc, h₅.trans hc⟩

/-- The fixed-predictor bound specialized to the original tensor-stability constant. -/
theorem diagonal_bounds_of_predictors (St : Strategy F m ι κ) (hm : 0 < m)
    (hq : 2 * d + 1 ≤ Fintype.card F) {R δ : ℝ} (hR : 1 ≤ R)
    (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) (P : POVM Word ι) (Q : POVM Word κ)
    (hPc : ∀ w ∉ code F m d, P.effect w = 0) (hQc : ∀ w ∉ code F m d, Q.effect w = 0)
    (hpB' : avg univ (fun x => pr St.state P (St.bobPoint x) (fun p b => p x ≠ b)) ≤
      6 * blockConstant R * m * δ)
    (hpQ' : pr St.state P Q (fun p q => p ≠ q) ≤ 6 * blockConstant R * m * δ) :
    St.ExperimentBounds P Q (min 1 ((72 + 252 * blockConstant R) * m * δ)) :=
  diagonal_bounds_of_predictors_const St hm hq (blockConstant_nonneg hR) hLegal hLoss P Q
    hPc hQc hpB' hpQ'

/-- Corollary 5.1, upper bound, including all five requested experiments, the cap by one,
and the unchanged state and local spaces. -/
theorem diagonal_upper (St : Strategy F m ι κ) (hm : 0 < m) (hq : 2 * d + 1 ≤ Fintype.card F)
    {R δ : ℝ} (hR : 1 ≤ R) (hCl : EndToEnd.Classical (code F m d) lineLaw R)
    (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) :
    St.FiveBounds d (min 1 ((72 + 252 * blockConstant R) * m * δ)) := by
  classical
  let gB (S : Finset Pt) (x : Pt) :=
    pr St.state (St.aliceLine S) (St.bobPoint x) (fun g b => g x ≠ b)
  let aH (S : Finset Pt) (x : Pt) :=
    pr St.state (St.alicePoint x) (St.bobLine S) (fun a h => a ≠ h x)
  let aB (x : Pt) := pr St.state (St.alicePoint x) (St.bobPoint x) (fun a b => a ≠ b)
  have hG0 : 0 ≤ diagAvg gB := diagAvg_nonneg fun _ _ => event_nonneg _ _ _ _
  have hH0 : 0 ≤ diagAvg aH := diagAvg_nonneg fun _ _ => event_nonneg _ _ _ _
  have hA0 : 0 ≤ avg univ aB := avg_nonneg _ fun _ _ => event_nonneg _ _ _ _
  change (diagAvg gB + diagAvg aH + avg univ aB) / 3 ≤ δ at hLoss
  have hGB : diagAvg gB ≤ 3 * δ := by linarith
  have hAH : diagAvg aH ≤ 3 * δ := by linarith
  have hAB : avg univ aB ≤ 3 * δ := by linarith
  have hδ : 0 ≤ δ := by linarith
  let G := MixedBlock.canonicalGame (Sig := F) (lineLaw_isPairLaw (F := F) (m := m) hm)
  let S : QuantumStrategy (Finset Pt) Pt Word F ι κ :=
    ⟨St.state, St.norm_state, St.aliceLine, St.bobPoint⟩
  have hLeg : LegalStrategy (code F m d) lineLaw S := by
    intro T hT g hg
    have h : T ∈ (lines : Finset (Finset Pt)) := by
      by_contra hn; simp [lineLaw, hn] at hT
    obtain ⟨x,v,_,rfl⟩ := mem_lines.mp h
    exact (hLegal x v g hg).1
  obtain ⟨P, Q, hP, hQ, hPc, hQc, hPB, hPQ, _⟩ :=
    line_soundness F m d hm hq R hR hCl G (MixedBlock.canonicalGame_isBlockGame _) ι κ S hLeg
  let K := blockConstant R
  let L : ℝ := 6 * K * m * δ
  have hK : 0 ≤ K := blockConstant_nonneg hR
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hLin : 1 - G.quantumWinProb S ≤ 6 * m * δ := by
    have ht := line_error_from_diagonal hm gB (fun _ _ => event_nonneg _ _ _ _)
    have hg := mul_le_mul_of_nonneg_left hGB (by positivity : (0 : ℝ) ≤ 2 * m)
    have he : 1 - G.quantumWinProb S = uniformLineAvg gB := uniform_game_loss St hm
    rw [he]
    linarith
  have hKL : K * (1 - G.quantumWinProb S) ≤ L := by
    have h := mul_le_mul_of_nonneg_left hLin hK
    dsimp only [L]
    linarith
  have hpB : avg univ (fun x => pr St.state P (St.bobPoint x) (fun p b => p x ≠ b)) ≤ L := by
    apply le_trans ?_ hKL
    simpa only [avg, card_univ, ← Finset.sum_div] using hPB
  exact ⟨P, Q, hP, hQ, hPc, hQc, diagonal_bounds_of_predictors St hm hq hR hLegal
    hLoss P Q hPc hQc hpB (hPQ.trans hKL)⟩

end Papers.LowTotalDegree.DiagonalSampling
