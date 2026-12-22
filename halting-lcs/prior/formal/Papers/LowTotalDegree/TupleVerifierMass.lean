module

public import Papers.LowTotalDegree.TupleVerifierComponents
public import Papers.LowTotalDegree.TupleAddressSplit
public import Papers.LowTotalDegree.TupleOutsideUnion
public import Papers.LowTotalDegree.TupleDecodeComposition
public import Papers.LowTotalDegree.TupleArrayDecoder
import Mathlib.Tactic

/-! The actual five predictions and Bob's identity check pay for the two
types of bad decoded polynomial tuples. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix MvPolynomial EndToEnd StrategyMatrix DiagonalSampling Cslib.Quantum
open BCSHalting.RecoveryDistance (prob_mono prob_map)
open scoped ComplexOrder Kronecker

variable {F U X Y ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype U]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {h d s : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)
local notation "Word" => (Pt → Sym)
local notation "Poly" => MvPolynomial (Fin h) F
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

private theorem avg_sum {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    avg univ (fun i => ∑ j, f i j) = ∑ j, avg univ (fun i => f i j) := by
  simp only [avg, ← Finset.sum_div]
  congr 1
  exact Finset.sum_comm

/-- The five terms telescope on the actual field answers, without a
projectivity assumption on the original submitted point or prediction POVMs. -/
theorem actual_five_prediction_chain {ρ : Density} (hρ : ρ.PosSemidef)
    (L : FiveLayout (Fin h)) (L₁ : U → X) (L₂ : U → Y)
    (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι) (B : U → Pt → POVM Sym κ)
    (P : U → POVM Word ι) (Q : U → POVM Word κ) {ε : ℝ}
    (hp : avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (P u) (B u z) (fun w b => w z ≠ b))) ≤ ε)
    (hq : avg univ (fun u => MixedBlock.prob ρ (P u) (Q u) (· ≠ ·)) ≤ ε) :
    (∑ i : Fin 5, avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (verifierPrediction L L₁ L₂ M i u z) (Q u)
        (fun b w => b ≠ w z (Sum.inl i))))) ≤
      30 * ε + 3 * ∑ i, verifierPredictionLoss ρ L L₁ L₂ M B i := by
  classical
  let c (b : Sym) (i : Fin 5) := b (Sum.inl i)
  let e (z : Pt) (w : Word) := c (w z)
  have hpq (u : U) (z : Pt) (i : Fin 5) :
      MixedBlock.prob ρ (verifierPrediction L L₁ L₂ M i u z) (Q u)
          (fun b w => b ≠ w z (Sum.inl i)) ≤
        3 * (MixedBlock.prob ρ (verifierPrediction L L₁ L₂ M i u z) (B u z)
          (fun b v => b ≠ v (Sum.inl i)) +
          MixedBlock.prob ρ (P u) (B u z) (fun w b => w z ≠ b) +
          MixedBlock.prob ρ (P u) (Q u) (· ≠ ·)) := by
    let R := verifierPrediction L L₁ L₂ M i u z
    have hC := prediction_chain hρ e z i R (P u) (mapOutcome c (B u z)) (Q u)
    have hR := prob_map hρ R (B u z) id c (fun b (v : Fin 5 → F) => b ≠ v i)
    rw [mapOutcome_id] at hR
    have hP := prob_map hρ (P u) (B u z) id c (fun w v => e z w ≠ v)
    rw [mapOutcome_id] at hP
    rw [hR, hP] at hC
    have hs := prob_mono hρ (P u) (B u z) (bad := fun w b => e z w ≠ c b)
      (worse := fun w b => w z ≠ b) (fun w b hn he => hn (congrArg c he))
    exact hC.trans (by dsimp [R, c] at *; linarith)
  have hEach (i : Fin 5) :
      (avg univ (fun u => avg univ (fun z =>
        MixedBlock.prob ρ (verifierPrediction L L₁ L₂ M i u z) (Q u)
          (fun b w => b ≠ w z (Sum.inl i))))) ≤
        3 * (verifierPredictionLoss ρ L L₁ L₂ M B i + ε + ε) := by
    have hAvg := avg_mono univ fun u (_ : u ∈ (univ : Finset U)) =>
      avg_mono univ fun z (_ : z ∈ (univ : Finset Pt)) => hpq u z i
    simp only [avg_scale, avg_add, avg_const (univ_nonempty : (univ : Finset Pt).Nonempty)] at hAvg
    unfold verifierPredictionLoss
    linarith
  calc
    _ ≤ ∑ i, 3 * (verifierPredictionLoss ρ L L₁ L₂ M B i + ε + ε) :=
      sum_le_sum fun i _ => hEach i
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Bob's marginal for a general answer alphabet, in the filtered-sum form
used by the outside-variable mass argument. -/
theorem right_mass {A B : Type} [Fintype A] [Fintype B] (ρ : Density)
    (M : POVM A ι) (N : POVM B κ) (bad : B → Prop) [DecidablePred bad] :
    MixedBlock.prob ρ M N (fun _ b => bad b) =
      ∑ b ∈ univ.filter bad, (((1 : Matrix ι ι ℂ) ⊗ₖ N.effect b) * ρ).trace.re := by
  classical
  unfold MixedBlock.prob
  rw [Finset.sum_comm, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : bad b
  · simp only [hb, ite_true, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul]
    have he : (∑ a, M.effect a ⊗ₖ N.effect b) = (∑ a, M.effect a) ⊗ₖ N.effect b := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [he, M.sum_effect]
  · simp [hb]

/-- A bad word has at least one component involving a variable outside its
designated address block. -/
def badOutside (L : FiveLayout (Fin h)) (hq : d < Fintype.card F) (w : Word) : Prop :=
  ∃ i : Fin 5, ¬∃ p : MvPolynomial (Fin (L.width i)) F, componentCode hq i w =
    rename (L.address i) p

set_option maxHeartbeats 1200000 in
-- Comparing finite masks over nested polynomial evaluation words needs more elaboration.
theorem actual_outside_mass {ρ : Density} (hρ : ρ.PosSemidef)
    (L : FiveLayout (Fin h)) (hinj : ∀ i, Function.Injective (L.address i))
    (L₁ : U → X) (L₂ : U → Y) (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) ι)
    (P : U → POVM Word ι) (Q : U → POVM Word κ) (hq : d < Fintype.card F)
    (hQ : ∀ u w, w ∉ tupleCode F (AnswerIndex h) h d → (Q u).effect w = 0) :
    (1 - (d : ℝ) / Fintype.card F) * avg univ (fun u =>
      MixedBlock.prob ρ (P u) (Q u) (fun _ w => badOutside L hq w)) ≤
      ∑ i : Fin 5, avg univ (fun u => avg univ (fun z =>
        MixedBlock.prob ρ (verifierPrediction L L₁ L₂ M i u z) (Q u)
          (fun b w => b ≠ w z (Sum.inl i)))) := by
  classical
  let bad (i : Fin 5) : Finset Word := univ.filter fun w =>
    ¬∃ p : MvPolynomial (Fin (L.width i)) F, componentCode hq i w = rename (L.address i) p
  have hb (w : Word) : badOutside L hq w ↔ ∃ i, w ∈ bad i := by
    simp [badOutside, bad]
  have hΔ : 0 ≤ 1 - (d : ℝ) / Fintype.card F := by
    have h : (d : ℝ) ≤ Fintype.card F := Nat.cast_le.mpr hq.le
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast Fintype.card_pos)).mpr h)
  have hu (u : U) :
      (1 - (d : ℝ) / Fintype.card F) *
          MixedBlock.prob ρ (P u) (Q u) (fun _ w => badOutside L hq w) ≤
        ∑ i : Fin 5, avg univ (fun z =>
          MixedBlock.prob ρ (verifierPrediction L L₁ L₂ M i u z) (Q u)
            (fun b w => b ≠ w z (Sum.inl i))) := by
    rw [right_mass, show univ.filter (badOutside L hq) =
        univ.filter (fun w => ∃ i, w ∈ bad i) from filter_congr (fun w _ => hb w)]
    let wt (w : Word) := (((1 : Matrix ι ι ℂ) ⊗ₖ (Q u).effect w) * ρ).trace.re
    have hwt (w : Word) : 0 ≤ wt w :=
      Comparison.re_trace_mul_nonneg (Matrix.PosSemidef.one.kronecker ((Q u).posSemidef w)) hρ
    change (1 - (d : ℝ) / Fintype.card F) *
      (∑ w ∈ univ.filter (fun w => ∃ i, w ∈ bad i), wt w) ≤ _
    have hm := mass_five_union bad wt hwt
    have hm' : (∑ w ∈ univ.filter (fun w => ∃ i, w ∈ bad i), wt w) ≤
        ∑ i, ∑ w ∈ bad i, wt w := by
      convert hm using 1
      exact sum_congr (by ext w; simp only [mem_filter]) (fun _ _ => rfl)
    calc
      _ ≤ (1 - (d : ℝ) / Fintype.card F) * ∑ i, ∑ w ∈ bad i, wt w :=
        mul_le_mul_of_nonneg_left hm' hΔ
      _ = ∑ i, (1 - (d : ℝ) / Fintype.card F) * ∑ w ∈ bad i, wt w :=
        mul_sum _ _ _
      _ ≤ _ := ?_
    refine sum_le_sum fun i _ => ?_
    apply (actual_address_prediction ρ hρ (L.address i) (hinj i)
      (fun y => mapOutcome readPrediction (M (predictionView L₁ L₂ i u y))) (Q u)
      (componentCode hq i) (fun w => tuplePolynomialLabel_degree hq w (Sum.inl i))
      (bad i) (fun w hw => (mem_filter.mp hw).2)).trans
    refine avg_mono univ fun z _ => ?_
    refine prob_mono_supported hρ _ _ (fun b w _ hw hn he => hn ?_)
    rw [tuplePolynomialLabel_eval hq _ (not_not.mp fun hc => hw (hQ u w hc))]
    exact he.symm
  have ha := avg_mono univ fun u (_ : u ∈ (univ : Finset U)) => hu u
  rw [avg_scale, avg_sum] at ha
  exact ha

/-- An invalid identity on the extracted tuple, using both the five answer
polynomials and all polynomial cofactor labels. -/
def badIdentity (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (hq : d < Fintype.card F) (w : Word) : Prop :=
  L.identityLeft G (componentCode hq · w) ≠
    certificateRight (fun j => tuplePolynomialLabel hq w (Sum.inr j))

set_option maxHeartbeats 800000 in
-- The identity checks elaborate nested polynomial evaluations and finite Born sums.
theorem actual_identity_mass {ρ : Density} (hρ : ρ.PosSemidef)
    (L : FiveLayout (Fin h)) (G : U → CircuitCheck (Fin h) s)
    (P : U → POVM Word ι) (Q : U → POVM Word κ) (B : U → Pt → POVM Sym κ)
    (hq : d < Fintype.card F) (hd : 1 ≤ d) (hfield : 2 * (3 * s + 3 + 5 * d) ≤ Fintype.card F)
    (hP : ∀ u w, w ∉ tupleCode F (AnswerIndex h) h d → (P u).effect w = 0)
    {ε : ℝ} (hp : avg univ (fun u => avg univ (fun z =>
      MixedBlock.prob ρ (P u) (B u z) (fun w b => w z ≠ b))) ≤ ε) :
    avg univ (fun u => MixedBlock.prob ρ (P u) (Q u) (fun w _ => badIdentity L (G u) hq w)) ≤
      2 * (verifierIdentityLoss ρ L G B + ε) := by
  classical
  let ev (w : Word) (z : Pt) (i : AnswerIndex h) := eval z (tuplePolynomialLabel hq w i)
  have hhalf (u : U) (w : Word) (hw : badIdentity L (G u) hq w) :
      (1 : ℝ) / 2 ≤ avg univ (fun z => @ite ℝ (¬identityAt L (G u) z (ev w z))
        (Classical.propDecidable _) 1 0) := by
    let g : Fin 5 → Poly := fun i => componentCode hq i w
    let c : Fin h → Poly := fun j => tuplePolynomialLabel hq w (Sum.inr j)
    have he (z : Pt) : ev w z = fun i => eval z (Sum.elim g c i) := by
      funext i
      cases i <;> rfl
    have hb := L.bad_identity_detection (G u) g c
      hd (fun i => tuplePolynomialLabel_degree hq w (Sum.inl i))
      (fun j => tuplePolynomialLabel_degree hq w (Sum.inr j)) hfield hw
    apply hb.trans
    refine avg_mono univ fun z _ => ?_
    have hii := identityAt_eval_tuple L (G u) g c z
    rw [← he] at hii
    by_cases hi : identityAt L (G u) z (ev w z)
    · simp [hi, hii.mp hi]
    · simp only [hi, not_false_eq_true, ite_true]
      split_ifs <;> norm_num
  have hPer (u : U) :
      MixedBlock.prob ρ (P u) (Q u) (fun w _ => badIdentity L (G u) hq w) ≤
        2 * (avg univ (fun z => rightEvent ρ (B u z) (fun b => ¬identityAt L (G u) z b)) +
          avg univ (fun z => MixedBlock.prob ρ (P u) (B u z) (fun w b => w z ≠ b))) := by
    have hi := identity_failure_mass hρ (P u) (Q u) (B u) ev
      (fun z b => ¬identityAt L (G u) z b) (badIdentity L (G u) hq) (hhalf u)
    simp_rw [rightEvent_eq] at hi
    apply hi.trans
    gcongr
    refine avg_mono univ fun z _ => ?_
    refine prob_mono_supported hρ _ _ (fun w b hw _ hn he => hn ?_)
    funext i
    exact (tuplePolynomialLabel_eval hq w (not_not.mp fun hc => hw (hP u w hc)) i z).trans
      (congrFun he i)
  have havg := avg_mono univ fun u (_ : u ∈ (univ : Finset U)) => hPer u
  simp only [avg_scale, avg_add] at havg
  unfold verifierIdentityLoss
  linarith

end Papers.LowTotalDegree.Tuple
