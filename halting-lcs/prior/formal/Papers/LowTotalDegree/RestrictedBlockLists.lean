module

public import Papers.LowTotalDegree.BCSHalting.SharpBlock
public import Papers.LowTotalDegree.TuplePureRank
import Mathlib.Tactic

/-! Restricted local answers: the block theorem controls the exclusion
rate of Bob's unqueried global decoded word. -/

@[expose] public section

namespace Papers.LowTotalDegree.RestrictedBlockLists

open Matrix Finset Cslib.PCP Cslib.Quantum EndToEnd StrategyMatrix FilterIteration
open BCSHalting (sharpBlockConstant)
open _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators Kronecker ComplexOrder

variable {X S I J : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable (allowed : Finset X → (X → S) → Prop) (μ : Finset X → ℝ)

open scoped Classical in
noncomputable def excluded (p : X → S) : ℝ :=
  ∑ b, μ b * if allowed b p then 0 else 1

noncomputable def θ (C : Finset (X → S)) (hC : C.Nonempty) : ℝ :=
  C.inf' hC (excluded allowed μ)

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
theorem joint_right_marginal {A B : Type} [Fintype A] [Fintype B]
    (ψ : EuclideanSpace ℂ (I × J)) (P : POVM A I) (Q : POVM B J) (b : B) :
    (∑ a, (P.kronecker Q).prob ψ (a,b)) =
      ((coeff ψ)ᴴ * (coeff ψ * (Q.effect b)ᵀ)).trace.re := by
  simp only [prob_trace, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum,
    ← Matrix.sum_mul, P.sum_effect, Matrix.one_mul]

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
theorem joint_right_zero {A B : Type} [Fintype A] [Fintype B]
    (ψ : EuclideanSpace ℂ (I × J)) (P : POVM A I) (Q : POVM B J) {a : A} {b : B}
    (h : Q.effect b = 0) : (P.kronecker Q).prob ψ (a,b) = 0 := by
  rw [prob_trace, h]
  simp

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
theorem joint_left_zero {A B : Type} [Fintype A] [Fintype B]
    (ψ : EuclideanSpace ℂ (I × J)) (P : POVM A I) (Q : POVM B J) {a : A} {b : B}
    (h : P.effect a = 0) : (P.kronecker Q).prob ψ (a,b) = 0 := by
  rw [prob_trace, h]
  simp

omit [DecidableEq S] in
open scoped Classical in
theorem exclusion_le_whole_block
    (C : Finset (X → S)) (hC : C.Nonempty) (hμ : ∀ b, 0 ≤ μ b)
    (hInv : ∀ b f g, (∀ x ∈ b, f x = g x) → allowed b f → allowed b g)
    (St : QuantumStrategy (Finset X) X (X → S) S I J)
    (hLegal : ExtendedBlock.Legal allowed μ St) (Q : POVM (X → S) J)
    (hQ : ∀ w ∉ C, Q.effect w = 0) :
    θ allowed μ C hC ≤
      ∑ b, μ b * pr St.state (St.alice b) Q (fun g w => ∃ x ∈ b, g x ≠ w x) := by
  classical
  let P₀ := St.alice ∅
  let v (w : X → S) := ∑ g, (P₀.kronecker Q).prob St.state (g,w)
  have hv (w) : 0 ≤ v w := sum_nonneg fun g _ => POVM.prob_nonneg _ _ _
  have hmass : ∑ w, v w = 1 := by
    unfold v
    rw [sum_comm, ← Fintype.sum_prod_type, POVM.sum_prob, St.norm_state, one_pow]
  have hv₀ (w : X → S) (hw : w ∉ C) : v w = 0 :=
    sum_eq_zero fun g _ => joint_right_zero _ _ _ (hQ w hw)
  have hMarg (b : Finset X) (w : X → S) :
      (∑ g, ((St.alice b).kronecker Q).prob St.state (g,w)) = v w :=
    (joint_right_marginal _ _ _ _).trans (joint_right_marginal _ _ _ _).symm
  calc
    _ = ∑ w, v w * θ allowed μ C hC := by rw [← sum_mul, hmass, one_mul]
    _ ≤ ∑ w, v w * excluded allowed μ w := by
      apply sum_le_sum
      intro w _
      by_cases hw : w ∈ C
      · exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hw) (hv w)
      · simp [hv₀ w hw]
    _ = ∑ b, μ b * ∑ w, if allowed b w then 0 else v w := by
      simp only [excluded, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      exact sum_congr rfl fun w _ => by split_ifs <;> ring
    _ ≤ _ := by
      apply sum_le_sum
      intro b _
      by_cases hb : μ b = 0
      · simp [hb]
      apply mul_le_mul_of_nonneg_left _ (hμ b)
      unfold pr
      rw [sum_comm]
      refine sum_le_sum fun w _ => ?_
      by_cases hw : allowed b w
      · rw [ite_eq_left hw]
        exact sum_nonneg fun g _ => by split_ifs <;> (first | exact POVM.prob_nonneg _ _ _ | rfl)
      · rw [ite_eq_right hw, ← hMarg b w]
        refine sum_le_sum fun g _ => ?_
        by_cases hg : allowed b g
        · have hm : ∃ x ∈ b, g x ≠ w x := by
            by_contra hn
            push Not at hn
            exact hw (hInv b g w hn hg)
          rw [ite_eq_left hm]
        · rw [joint_left_zero _ _ _ (hLegal b hb g hg)]
          split_ifs <;> exact le_rfl

omit [DecidableEq S] in
open scoped Classical in
theorem quantum_loss_eq (G : TwoProverGame (Finset X) X (X → S) S)
    (hG : IsBlockGame μ G) (hPair : IsPairLaw μ)
    (St : QuantumStrategy (Finset X) X (X → S) S I J) :
    MixedBlock.loss (Tuple.pureStateDensity St.state) μ St.alice St.bob =
      1 - G.quantumWinProb St := by
  classical
  unfold MixedBlock.loss
  simp only [Tuple.pureStateDensity_prob]
  rw [G.quantumWinProb_eq_sum, ← query_sum hPair]
  simp only [Fintype.sum_prod_type, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
  have hπ : (G.questions (b,x)).toReal = queryWeight μ (b,x) := by
    rw [hG.questions]
    unfold queryWeight
    ring
  rw [hπ]
  conv_rhs =>
    lhs
    rw [← mul_one (queryWeight μ (b,x))]
  rw [← mul_sub]
  congr 1
  rw [← St.sum_prob b x, ← sum_sub_distrib]
  unfold pr
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by
    by_cases he : a x = y
    · simp [hG.accepts, he, QuantumStrategy.prob_eq]
    · simp [hG.accepts, he, QuantumStrategy.prob]

open scoped Classical in
/-- The actual quantum strategy bound for the test with restricted lists,
on its original state and with the unrestricted block constant. -/
theorem restricted_strategy_lower
    (C : Finset (X → S)) {χ R : ℝ}
    (legal : Finset X → (X → S) → Prop) (h : ExtendedBlock.Hyp C legal μ χ R)
    (hSub : ∀ b w, allowed b w → legal b w)
    (hInv : ∀ b f g, (∀ x ∈ b, f x = g x) → allowed b f → allowed b g)
    (G : TwoProverGame (Finset X) X (X → S) S) (hG : IsBlockGame μ G)
    (St : QuantumStrategy (Finset X) X (X → S) S I J)
    (hLegal : ExtendedBlock.Legal allowed μ St) :
    θ allowed μ C h.nonempty / sharpBlockConstant R ≤ 1 - G.quantumWinProb St := by
  have h0 : ExtendedBlock.Legal legal μ St :=
    fun b hb g hg => hLegal b hb g (fun hg' => hg (hSub b g hg'))
  obtain ⟨P, Q, _, _, _, hQ, _, _, hLoss⟩ := BCSHalting.sharp_block
    (Tuple.pureStateDensity_pos St.state) (Tuple.pureStateDensity_trace St.state St.norm_state)
    h St.alice St.bob h0
  simp only [Tuple.pureStateDensity_prob, quantum_loss_eq μ G hG h.pair St] at hLoss
  have hK : 0 < sharpBlockConstant R := by
    unfold sharpBlockConstant
    positivity [h.one_le_R]
  exact (div_le_iff₀ hK).mpr (by
    rw [mul_comm]
    exact (exclusion_le_whole_block allowed μ C h.nonempty h.pair.nonneg hInv St hLegal Q hQ).trans
      hLoss)

section Values

omit [Fintype S] in
open scoped Classical in
theorem deterministic_rejection
    (G : TwoProverGame (Finset X) X (X → S) S) (hG : IsBlockGame μ G) (hμ : IsPairLaw μ)
    (a : Finset X → X → S) (p : X → S) :
    1 - G.winProb a p = ∑ j : Finset X × X, if a j.1 j.2 ≠ p j.2 then queryWeight μ j else 0 := by
  classical
  have hπ (j : Finset X × X) : (G.questions j).toReal = queryWeight μ j := by
    obtain ⟨b,x⟩ := j
    rw [hG.questions]
    unfold queryWeight
    ring
  have win : G.winProb a p =
      ∑ j : Finset X × X, if a j.1 j.2 = p j.2 then queryWeight μ j else 0 := by
    unfold TwoProverGame.winProb
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
    · refine sum_congr rfl fun j _ => ?_
      by_cases h : a j.1 j.2 = p j.2
      · simp [hG.accepts, h, hπ]
      · simp [hG.accepts, h]
    · intro j _
      unfold Set.indicator
      split <;> (first | exact G.questions.apply_ne_top _ | exact ENNReal.zero_ne_top)
  rw [win, ← query_sum hμ, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by by_cases h : a j.1 j.2 = p j.2 <;> simp [h]

omit [Fintype S] [DecidableEq S] in
open scoped Classical in
theorem deterministic_minimizer
    (C : Finset (X → S)) (hC : C.Nonempty) (hChoose : ∀ b, ∃ a, allowed b a)
    (G : TwoProverGame (Finset X) X (X → S) S) (hG : IsBlockGame μ G) (hμ : IsPairLaw μ) :
    ∃ a : Finset X → X → S, ∃ p : X → S,
      (∀ b, allowed b (a b)) ∧ 1 - G.winProb a p ≤ θ allowed μ C hC := by
  classical
  obtain ⟨p, _, hp⟩ := exists_mem_eq_inf' hC (excluded allowed μ)
  choose r hr using hChoose
  let a (b : Finset X) := if allowed b p then p else r b
  refine ⟨a, p, fun b => ?_, ?_⟩
  · by_cases h : allowed b p
    · simpa only [a, ite_eq_left h] using h
    · simpa only [a, ite_eq_right h] using hr b
  rw [deterministic_rejection μ G hG hμ a p, θ, hp, Fintype.sum_prod_type]
  refine sum_le_sum fun b _ => ?_
  by_cases h : allowed b p
  · simp [a, h]
  · rw [ite_eq_right h, mul_one]
    calc
      _ ≤ ∑ x, queryWeight μ (b,x) :=
        sum_le_sum fun x _ => by split_ifs <;> (first | exact le_rfl | exact query_nonneg hμ _)
      _ = μ b := by
        simp only [queryWeight, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_boole]
        have hset : (univ.filter fun x => x ∈ b) = b := by ext x; simp
        rw [hset]
        by_cases hb : μ b = 0
        · simp [hb]
        · have hcard : b.card ≠ 0 := by
            have := hμ.two_le_of_ne_zero b hb
            omega
          have hp : (b.card : ℝ) ≠ 0 := by exact_mod_cast hcard
          rw [div_self hp, mul_one]

def RestrictedClassicalScores (G : TwoProverGame (Finset X) X (X → S) S) : Set ℝ :=
  {v | ∃ a : Finset X → X → S, ∃ p : X → S,
    (∀ b, μ b ≠ 0 → allowed b (a b)) ∧ G.winProb a p = v}

def RestrictedQuantumScores (G : TwoProverGame (Finset X) X (X → S) S) : Set ℝ :=
  {v | ∃ n m, ∃ St : QuantumStrategy (Finset X) X (X → S) S (Fin n) (Fin m),
    ExtendedBlock.Legal allowed μ St ∧ G.quantumWinProb St = v}

open scoped Classical in
theorem restricted_list_values (C : Finset (X → S)) {χ R : ℝ}
    (legal : Finset X → (X → S) → Prop) (h : ExtendedBlock.Hyp C legal μ χ R)
    (hSub : ∀ b w, allowed b w → legal b w)
    (hInv : ∀ b f g, (∀ x ∈ b, f x = g x) → allowed b f → allowed b g)
    (hChoose : ∀ b, ∃ a, allowed b a)
    (G : TwoProverGame (Finset X) X (X → S) S) (hG : IsBlockGame μ G) :
    let D := θ allowed μ C h.nonempty
    let vQ := sSup (RestrictedQuantumScores allowed μ G)
    let vC := sSup (RestrictedClassicalScores allowed μ G)
    D / sharpBlockConstant R ≤ 1 - vQ ∧ 1 - vQ ≤ 1 - vC ∧ 1 - vC ≤ D := by
  classical
  let cs := RestrictedClassicalScores allowed μ G
  let qs := RestrictedQuantumScores allowed μ G
  have hQ (v : ℝ) (hv : v ∈ qs) : v ≤ 1 := by
    obtain ⟨n,m,St,hLegal,rfl⟩ := hv
    exact G.quantumWinProb_le_one St
  have hC (v : ℝ) (hv : v ∈ cs) : v ≤ 1 := by
    obtain ⟨a,b,hLegal,rfl⟩ := hv
    exact G.winProb_le_one a b
  have hCQ : cs ⊆ qs := by
    rintro v ⟨a,b,hab,rfl⟩
    refine ⟨1, 1, QuantumStrategy.ofDeterministic a b, ?_,
      G.quantumWinProb_ofDeterministic a b⟩
    intro j hj g hg
    have hne : g ≠ a j := fun he => hg (he.symm ▸ hab j hj)
    simp [QuantumStrategy.ofDeterministic, POVM.const, hne]
  obtain ⟨a,b,hAllowed,hLoss⟩ := deterministic_minimizer allowed μ C h.nonempty hChoose G hG h.pair
  have hc : G.winProb a b ∈ cs := ⟨a,b,fun j _ => hAllowed j,rfl⟩
  have hQbd : BddAbove qs := ⟨1, fun v hv => hQ v hv⟩
  have hCbd : BddAbove cs := ⟨1, fun v hv => hC v hv⟩
  dsimp only
  constructor
  · have hBound : sSup qs ≤ 1 - θ allowed μ C h.nonempty / sharpBlockConstant R := by
      apply csSup_le ⟨_, hCQ hc⟩
      rintro v ⟨n,m,St,hLegal,rfl⟩
      linarith only [restricted_strategy_lower allowed μ C legal h hSub hInv G hG St hLegal]
    linarith only [hBound]
  · constructor
    · exact sub_le_sub_left (csSup_le ⟨_, hc⟩ (fun _ hv => le_csSup hQbd (hCQ hv))) _
    · exact (sub_le_sub_left (le_csSup hCbd hc) 1).trans hLoss

open scoped Classical in
theorem restricted_attained_perfection (C : Finset (X → S)) {χ R : ℝ}
    (legal : Finset X → (X → S) → Prop) (h : ExtendedBlock.Hyp C legal μ χ R)
    (hSub : ∀ b w, allowed b w → legal b w)
    (hInv : ∀ b f g, (∀ x ∈ b, f x = g x) → allowed b f → allowed b g)
    (hChoose : ∀ b, ∃ a, allowed b a)
    (G : TwoProverGame (Finset X) X (X → S) S) (hG : IsBlockGame μ G)
    (hValue : sSup (RestrictedQuantumScores allowed μ G) = 1) :
    ∃ a : Finset X → X → S, ∃ p : X → S, (∀ b, allowed b (a b)) ∧ G.winProb a p = 1 := by
  have hq := (restricted_list_values allowed μ C legal h hSub hInv hChoose G hG).1
  rw [hValue, sub_self] at hq
  have hK : 0 < sharpBlockConstant R := by unfold sharpBlockConstant; positivity [h.one_le_R]
  have hθ : θ allowed μ C h.nonempty ≤ 0 :=
    (div_le_iff₀ hK).mp hq |>.trans_eq (zero_mul _)
  obtain ⟨a, p, hLegal, hLoss⟩ := deterministic_minimizer allowed μ C h.nonempty hChoose G hG h.pair
  exact ⟨a, p, hLegal, le_antisymm (G.winProb_le_one a p) (by linarith only [hθ, hLoss])⟩

end Values
end Papers.LowTotalDegree.RestrictedBlockLists
