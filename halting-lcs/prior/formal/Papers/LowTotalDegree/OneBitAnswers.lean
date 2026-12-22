module

public import Papers.LowTotalDegree.MixedBlockSoundness
public import Papers.LowTotalDegree.UniformSigns
import Mathlib.Tactic

/-!
# One-bit answers

Corollary 5.3 of the source, as in Section 7 of revised `tensor-stability.tex`.
A single field-valued PGM at each point is constructed on Bob's original space.
All final probability bounds concern the original state and original bit POVMs.
-/

@[expose] public section

namespace Papers.LowTotalDegree.OneBitAnswers

open Matrix Finset Cslib.Quantum Comparison StrategyMatrix FilterIteration PGM
open MixedBlock (prob)
open _root_.Papers.LowTotalDegree.Filter
open TracialSignDecoding (signed mismatch signDist signDist_orthogonal)
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ X S T A B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] [Fintype T] [Fintype A] [Fintype B]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- The distribution of sign queries: independent weights, and orthogonal signs. -/
structure SignLaw (p : T → ℝ) (tag : T → S → Bool) : Prop where
  nonneg : ∀ t, 0 ≤ p t
  sum_one : ∑ t, p t = 1
  orthogonal : ∀ a b, ∑ t, p t * (signed (tag t a) * signed (tag t b)) =
    if a = b then 1 else 0

omit [Fintype S] in
theorem sign_mismatch {p : T → ℝ} {tag : T → S → Bool} (h : SignLaw p tag) (a b : S) :
    ∑ t, p t * mismatch (tag t a) (tag t b) = mismatch a b / 2 := by
  by_cases he : a = b
  · subst b
    simp [mismatch]
  · simpa only [signDist, mismatch, he, ite_false] using
      signDist_orthogonal p h.sum_one (fun a t => tag t a) h.orthogonal he

omit [Fintype X] [DecidableEq X] [Fintype S] in
/-- Testing with an independent sign has exactly half the symbol mismatch probability. -/
theorem prob_sign_half {p : T → ℝ} {tag : T → S → Bool} (h : SignLaw p tag)
    (ρ : Density) (M : POVM A ι) (N : POVM B κ) (f : A → S) (g : B → S) :
    ∑ t, p t * prob ρ M N (fun a b => tag t (f a) ≠ tag t (g b)) =
      prob ρ M N (fun a b => f a ≠ g b) / 2 := by
  classical
  simp only [prob, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  let r := ((M.effect a ⊗ₖ N.effect b) * ρ).trace.re
  calc _ = ∑ t, (p t * mismatch (tag t (f a)) (tag t (g b))) * r := by
          refine sum_congr rfl fun t _ => ?_
          by_cases he : tag t (f a) = tag t (g b) <;> simp [mismatch, he, r]
    _ = _ := by
      rw [← Finset.sum_mul, sign_mismatch h]
      by_cases he : f a = g b <;> simp [mismatch, he, r, div_eq_mul_inv, mul_comm]

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
private theorem map_prob {ρ : Density} (hρ : ρ.PosSemidef)
    {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
    (M : POVM A ι) (N : POVM B κ) (f : A → C) (g : B → D) (bad : C → D → Prop) :
    prob ρ (mapOutcome f M) (mapOutcome g N) bad = prob ρ M N (fun a b => bad (f a) (g b)) := by
  rw [prob, ← MixedDensity.column_event hρ, prob, ← MixedDensity.column_event hρ]
  exact sum_congr rfl fun i _ => pr_mapOutcome _ f g M N bad

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
private theorem map_prob_left {ρ : Density} (hρ : ρ.PosSemidef)
    {C : Type} [Fintype C] [DecidableEq C]
    (M : POVM A ι) (N : POVM B κ) (f : A → C) (bad : C → B → Prop) :
    prob ρ (mapOutcome f M) N bad = prob ρ M N (fun a b => bad (f a) b) := by
  classical
  simpa only [mapOutcome_id, id_eq] using map_prob hρ M N f id bad

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
private theorem map_prob_right {ρ : Density} (hρ : ρ.PosSemidef)
    {D : Type} [Fintype D] [DecidableEq D]
    (M : POVM A ι) (N : POVM B κ) (g : B → D) (bad : A → D → Prop) :
    prob ρ M (mapOutcome g N) bad = prob ρ M N (fun a b => bad a (g b)) := by
  classical
  simpa only [mapOutcome_id, id_eq] using map_prob hρ M N id g bad

section Ensembles

open scoped Kronecker

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
private noncomputable def induced {ρ : Density} (hρ : ρ.PosSemidef) (M : POVM A ι) (a : A) :
    Matrix κ κ ℂ :=
  ∑ i, (MixedDensity.column hρ i)ᴴ * M.effect a * MixedDensity.column hρ i

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
private theorem induced_pos {ρ : Density} (hρ : ρ.PosSemidef) (M : POVM A ι) (a : A) :
    (induced hρ M a).PosSemidef :=
  posSemidef_sum _ fun i _ => (M.posSemidef a).conjTranspose_mul_mul_same (MixedDensity.column hρ i)

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
open scoped Classical in
private theorem prob_induced {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM A ι) (N : POVM B κ) (bad : A → B → Prop) :
    prob ρ M N bad = ∑ a, ∑ b, if bad a b then
      ((transposePOVM N).effect b * induced hρ M a).trace.re else 0 := by
  rw [prob, ← MixedDensity.column_event hρ]
  simp only [EndToEnd.pr]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : bad a b
  · simp only [h, ite_true, induced, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [prob_trace, coeff_hs]
    rw [show (MixedDensity.column hρ i)ᴴ *
      (M.effect a * MixedDensity.column hρ i * (N.effect b)ᵀ) =
      ((MixedDensity.column hρ i)ᴴ * M.effect a * MixedDensity.column hρ i) *
        (N.effect b)ᵀ by simp only [Matrix.mul_assoc], trace_mul_comm]
    rfl
  · simp [h]

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
private theorem ensemble_event (ω : A → Matrix κ κ ℂ) (N : POVM B κ)
    [DecidableEq B] (f : A → B) :
    (∑ a, ω a).trace.re -
      ∑ b, ((transposePOVM N).effect b * ∑ a ∈ univ.filter (fun a => f a = b), ω a).trace.re =
      ∑ a, ∑ b, if f a ≠ b then ((transposePOVM N).effect b * ω a).trace.re else 0 := by
  let K := transposePOVM N
  have htotal : (∑ a, ω a).trace.re = ∑ a, ∑ b, (K.effect b * ω a).trace.re := by
    rw [trace_sum, Complex.re_sum]
    exact sum_congr rfl fun a _ => by
      rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, K.sum_effect, Matrix.one_mul]
  have happ : ∑ b, (K.effect b * ∑ a ∈ univ.filter (fun a => f a = b), ω a).trace.re =
      ∑ a, (K.effect (f a) * ω a).trace.re := by
    rw [sum_eval (fun a (_ : Unit) => f a) () (fun b a => (K.effect b * ω a).trace.re)]
    exact sum_congr rfl fun b _ => by simp only [Matrix.mul_sum, trace_sum, Complex.re_sum]
  change _ - (∑ b, (K.effect b * ∑ a ∈ univ.filter (fun a => f a = b), ω a).trace.re) = _
  rw [htotal, happ, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h : ∑ b, (if f a = b then (K.effect b * ω a).trace.re else 0) =
      (K.effect (f a) * ω a).trace.re := by simp
  rw [← h, ← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by by_cases he : f a = b <;> simp [he, K]

/-- The ensemble of original symbols at a fixed point. Its weights include the marginal
probability of drawing that point; thus no division by a marginal is needed. -/
@[no_expose] noncomputable def pointEnsemble {ρ : Density} (hρ : ρ.PosSemidef) (μ : Finset X → ℝ)
    (Alice : Finset X → POVM (X → S) ι) (x : X) (a : S) : Matrix κ κ ℂ :=
  ∑ b, (queryWeight μ (b, x) : ℂ) • induced hρ (mapOutcome (fun g => g x) (Alice b)) a

private theorem pointEnsemble_pos {ρ : Density} (hρ : ρ.PosSemidef) {μ : Finset X → ℝ}
    (hμ : IsPairLaw μ) (Alice : Finset X → POVM (X → S) ι) (x : X) (a : S) :
    (pointEnsemble hρ μ Alice x a).PosSemidef :=
  posSemidef_sum _ fun b _ => (induced_pos hρ _ _).smul
    (Complex.zero_le_real.mpr (query_nonneg hμ (b, x)))

private theorem pointEnsemble_event {ρ : Density} (hρ : ρ.PosSemidef) (μ : Finset X → ℝ)
    (Alice : Finset X → POVM (X → S) ι) (x : X) (N : POVM Bool κ) (f : S → Bool) :
    let ω := pointEnsemble hρ μ Alice x
    (∑ a, ω a).trace.re -
      ∑ b, ((transposePOVM N).effect b * ∑ a ∈ univ.filter (fun a => f a = b), ω a).trace.re =
        ∑ B, queryWeight μ (B, x) * prob ρ (Alice B) N (fun g b => f (g x) ≠ b) := by
  dsimp only
  rw [ensemble_event]
  have h (B : Finset X) : prob ρ (Alice B) N (fun g b => f (g x) ≠ b) =
      ∑ a, ∑ b, if f a ≠ b then
        ((transposePOVM N).effect b * induced hρ (mapOutcome (fun g => g x) (Alice B)) a).trace.re
      else 0 := by
    rw [← map_prob_left hρ (Alice B) N (fun g => g x) (fun a b => f a ≠ b)]
    rw [prob_induced hρ]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      by_cases he : f a = b <;> simp [he]
  simp only [h, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases he : f a = b
  · simp [he]
  · simp [he, pointEnsemble, Matrix.mul_sum, trace_sum, Complex.re_sum, trace_smul]

end Ensembles


section Recovery

variable [Nonempty S]

omit [Fintype A] [Fintype B] in
private theorem point_pgm {ρ : Density} (hρ : ρ.PosSemidef) {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (Alice : Finset X → POVM (X → S) ι) (Bob : X → T → POVM Bool κ)
    {p : T → ℝ} {tag : T → S → Bool} (hsign : SignLaw p tag) (x : X) :
    ∃ Y : POVM S κ, (∑ t, p t * ∑ B, queryWeight μ (B, x) *
      prob ρ (Alice B) Y (fun g y => tag t (g x) ≠ tag t y)) ≤
      2 * ∑ t, p t * ∑ B, queryWeight μ (B, x) *
        prob ρ (Alice B) (Bob x t) (fun g b => tag t (g x) ≠ b) := by
  classical
  let ω := pointEnsemble hρ μ Alice x
  have hω : ∀ a, (ω a).PosSemidef := pointEnsemble_pos hρ hμ Alice x
  let a₀ : S := Classical.choice inferInstance
  let u : S → ℝ := fun a => if a = a₀ then 1 else 0
  have hu : ∀ a, 0 ≤ u a := by intro a; unfold u; split <;> norm_num
  have hu1 : ∑ a, u a = 1 := by simp [u]
  have hH := pgm_isPOVM hω hu hu1
  let H : POVM S κ := ⟨pgm ω u, hH.1, hH.2⟩
  let Y := transposePOVM H
  refine ⟨Y, ?_⟩
  have hg (t : T) (b : Bool) :
      (transposePOVM (mapOutcome (tag t) Y)).effect b =
        ∑ a ∈ univ.filter (fun a => tag t a = b), pgm ω u a := by
    change (∑ a ∈ univ.filter (fun a => tag t a = b), (pgm ω u a)ᵀ)ᵀ = _
    simp only [Matrix.transpose_sum, Matrix.transpose_transpose]
  have h := (pgm_lemma hω hu hu1 p hsign.nonneg tag (fun t => (transposePOVM (Bob x t)).effect)
    (fun t => ⟨(transposePOVM (Bob x t)).posSemidef, (transposePOVM (Bob x t)).sum_effect⟩)).1
  have hL (t : T) : (∑ a, ω a).trace.re -
      ∑ b, ((∑ a ∈ univ.filter (fun a => tag t a = b), pgm ω u a) *
        ∑ a ∈ univ.filter (fun a => tag t a = b), ω a).trace.re =
      ∑ B, queryWeight μ (B, x) * prob ρ (Alice B) Y
        (fun g y => tag t (g x) ≠ tag t y) := by
    simp only [← hg]
    rw [pointEnsemble_event hρ μ Alice x (mapOutcome (tag t) Y) (tag t)]
    exact sum_congr rfl fun B _ => congrArg (queryWeight μ (B, x) * ·)
      (map_prob_right hρ (Alice B) Y (tag t) (fun g b => tag t (g x) ≠ b))
  have hR (t : T) : (∑ a, ω a).trace.re -
      ∑ b, ((transposePOVM (Bob x t)).effect b *
        ∑ a ∈ univ.filter (fun a => tag t a = b), ω a).trace.re =
      ∑ B, queryWeight μ (B, x) * prob ρ (Alice B) (Bob x t) (fun g b => tag t (g x) ≠ b) :=
    pointEnsemble_event hρ μ Alice x (Bob x t) (tag t)
  simpa only [hL, hR] using h

omit [Fintype A] [Fintype B] [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] in
private theorem swap_query (μ : Finset X → ℝ) (p : T → ℝ) (f : Finset X → X → T → ℝ) :
    (∑ j : Finset X × X, queryWeight μ j * ∑ t, p t * f j.1 j.2 t) =
      ∑ x, ∑ t, p t * ∑ B, queryWeight μ (B, x) * f B x t := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun B _ => ?_
  ring

omit [Fintype A] [Fintype B] in
/-- Loss of the original strategy in the independent one-bit test. -/
noncomputable def bitLoss (ρ : Density) (μ : Finset X → ℝ) (p : T → ℝ) (tag : T → S → Bool)
    (Alice : Finset X → POVM (X → S) ι) (Bob : X → T → POVM Bool κ) : ℝ :=
  ∑ j : Finset X × X, queryWeight μ j * ∑ t, p t *
    prob ρ (Alice j.1) (Bob j.2 t) (fun g b => tag t (g j.2) ≠ b)

omit [Fintype A] [Fintype B] in
/-- Mean mismatch of the signs of Alice's symbol and the reconstructed symbol. -/
noncomputable def proxyLoss (ρ : Density) (μ : Finset X → ℝ) (p : T → ℝ) (tag : T → S → Bool)
    (Alice : Finset X → POVM (X → S) ι) (Y : X → POVM S κ) : ℝ :=
  ∑ j : Finset X × X, queryWeight μ j * ∑ t, p t *
    prob ρ (Alice j.1) (Y j.2) (fun g y => tag t (g j.2) ≠ tag t y)

omit [Fintype A] [Fintype B] in
/-- The per-point PGMs have at most twice the bit-test loss, and at most four times that loss
when compared as field-valued symbol measurements. -/
theorem exists_symbol_predictor {ρ : Density} (hρ : ρ.PosSemidef) {μ : Finset X → ℝ}
    (hμ : IsPairLaw μ) (Alice : Finset X → POVM (X → S) ι) (Bob : X → T → POVM Bool κ)
    {p : T → ℝ} {tag : T → S → Bool} (hsign : SignLaw p tag) :
    ∃ Y : X → POVM S κ, proxyLoss ρ μ p tag Alice Y ≤ 2 * bitLoss ρ μ p tag Alice Bob ∧
      MixedBlock.loss ρ μ Alice Y ≤ 4 * bitLoss ρ μ p tag Alice Bob := by
  choose Y hY using point_pgm hρ hμ Alice Bob hsign
  have hproxy : proxyLoss ρ μ p tag Alice Y ≤ 2 * bitLoss ρ μ p tag Alice Bob := by
    unfold proxyLoss bitLoss
    rw [swap_query μ p (fun B x t => prob ρ (Alice B) (Y x) (fun g y => tag t (g x) ≠ tag t y)),
      swap_query μ p (fun B x t => prob ρ (Alice B) (Bob x t) (fun g b => tag t (g x) ≠ b)),
      Finset.mul_sum]
    exact sum_le_sum fun x _ => hY x
  have he : proxyLoss ρ μ p tag Alice Y = MixedBlock.loss ρ μ Alice Y / 2 := by
    unfold proxyLoss MixedBlock.loss
    rw [Finset.sum_div]
    exact sum_congr rfl fun j _ => by
      have h := prob_sign_half hsign ρ (Alice j.1) (Y j.2) (fun g => g j.2) id
      simp only [id_eq] at h
      rw [h, mul_div_assoc]
  exact ⟨Y, hproxy, by linarith⟩

end Recovery


section FinalComparison

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
private theorem prob_nonneg {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM A ι) (N : POVM B κ) (bad : A → B → Prop) : 0 ≤ prob ρ M N bad := by
  rw [prob_induced hρ]
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  split
  · exact re_trace_mul_nonneg ((transposePOVM N).posSemidef b) (induced_pos hρ M a)
  · exact le_rfl

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] [Fintype A] [Fintype B] in
private theorem density_chain {ρ : Density} (hρ : ρ.PosSemidef)
    (M P : POVM Bool ι) (N Q : POVM Bool κ) :
    prob ρ M Q (· ≠ ·) ≤ 3 * (prob ρ M N (· ≠ ·) + prob ρ P N (· ≠ ·) +
      prob ρ P Q (· ≠ ·)) := by
  have h (U : POVM Bool ι) (V : POVM Bool κ) :
      prob ρ U V (· ≠ ·) = ∑ i, rectLoss (MixedDensity.column hρ i) U.effect
        (transposePOVM V).effect := by
    rw [prob, ← MixedDensity.column_event hρ]
    refine sum_congr rfl fun i _ => ?_
    have he := rectLoss_eq_pr (Dilation.hs (MixedDensity.column hρ i)) U V
    rwa [coeff_hs, eq_comm] at he
  simp only [h, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  calc _ ≤ 3 * (rectLoss (MixedDensity.column hρ i) M.effect (transposePOVM N).effect +
      rectLoss (MixedDensity.column hρ i) P.effect (transposePOVM N).effect +
      rectLoss (MixedDensity.column hρ i) P.effect (transposePOVM Q).effect) :=
      rect_chain3 _ ⟨M.posSemidef, M.sum_effect⟩
        ⟨(transposePOVM N).posSemidef, (transposePOVM N).sum_effect⟩
        ⟨P.posSemidef, P.sum_effect⟩
        ⟨(transposePOVM Q).posSemidef, (transposePOVM Q).sum_effect⟩
    _ = _ := by ring

omit [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq S] in
private theorem bit_chain {ρ : Density} (hρ : ρ.PosSemidef)
    (M P : POVM A ι) (Y : POVM S κ) (N : POVM Bool κ)
    (f : A → Bool) (g : S → Bool) :
    prob ρ M N (fun a b => f a ≠ b) ≤
      3 * (prob ρ M Y (fun a y => f a ≠ g y) + prob ρ P Y (fun a y => f a ≠ g y) +
        prob ρ P N (fun a b => f a ≠ b)) := by
  have h := density_chain hρ (mapOutcome f M) (mapOutcome f P) (mapOutcome g Y) N
  simpa only [map_prob hρ, map_prob_left hρ] using h

omit [Fintype S] [DecidableEq S] [Fintype A] [Fintype B] [Fintype T] in
private theorem point_average {μ : Finset X → ℝ} (hμ : IsPairLaw μ) (f : X → ℝ) :
    ∑ j : Finset X × X, queryWeight μ j * f j.2 = ∑ x, f x / Fintype.card X := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change (∑ B, queryWeight μ (B, x) * f x) = _
  rw [← Finset.sum_mul, show (∑ B, queryWeight μ (B, x)) =
    1 / Fintype.card X from hμ.marginal_eq x]
  ring

omit [Fintype A] [Fintype B] in
/-- The first final comparison uses a uniform point and the independently sampled sign. -/
noncomputable def pointBitLoss (ρ : Density) (p : T → ℝ) (tag : T → S → Bool)
    (P : POVM (X → S) ι) (Bob : X → T → POVM Bool κ) : ℝ :=
  ∑ x, (∑ t, p t * prob ρ P (Bob x t) (fun w b => tag t (w x) ≠ b)) / Fintype.card X

omit [Fintype A] [Fintype B] in
private theorem final_bit_comparison {ρ : Density} (hρ : ρ.PosSemidef)
    {μ : Finset X → ℝ} (hμ : IsPairLaw μ) (Alice : Finset X → POVM (X → S) ι)
    (Bob : X → T → POVM Bool κ) (Y : X → POVM S κ) (P : POVM (X → S) ι)
    {p : T → ℝ} {tag : T → S → Bool} (hsign : SignLaw p tag) :
    pointBitLoss ρ p tag P Bob ≤ 3 * (((∑ x, prob ρ P (Y x) (fun w y => w x ≠ y) /
      Fintype.card X)) + proxyLoss ρ μ p tag Alice Y + bitLoss ρ μ p tag Alice Bob) := by
  let f (j : Finset X × X) (t : T) := prob ρ P (Bob j.2 t) (fun w b => tag t (w j.2) ≠ b)
  let g (j : Finset X × X) (t : T) := prob ρ P (Y j.2) (fun w y => tag t (w j.2) ≠ tag t y)
  let d (j : Finset X × X) (t : T) :=
    prob ρ (Alice j.1) (Y j.2) (fun w y => tag t (w j.2) ≠ tag t y)
  let l (j : Finset X × X) (t : T) :=
    prob ρ (Alice j.1) (Bob j.2 t) (fun w b => tag t (w j.2) ≠ b)
  have h j t : f j t ≤ 3 * (g j t + d j t + l j t) :=
    bit_chain hρ P (Alice j.1) (Y j.2) (Bob j.2 t) (fun w => tag t (w j.2)) (tag t)
  have hg (j : Finset X × X) : ∑ t, p t * g j t ≤ prob ρ P (Y j.2) (fun w y => w j.2 ≠ y) := by
    have he := prob_sign_half hsign ρ P (Y j.2) (fun w => w j.2) id
    simp only [id_eq] at he
    change (∑ t, p t * prob ρ P (Y j.2) (fun w y => tag t (w j.2) ≠ tag t y)) ≤ _
    rw [he]
    linarith [prob_nonneg hρ P (Y j.2) (fun w y => w j.2 ≠ y)]
  have hg' : ∑ j, queryWeight μ j * ∑ t, p t * g j t ≤
      ∑ x, prob ρ P (Y x) (fun w y => w x ≠ y) / Fintype.card X := by
    rw [← point_average hμ]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg j) (query_nonneg hμ j)
  rw [pointBitLoss, ← point_average hμ]
  change (∑ j, queryWeight μ j * ∑ t, p t * f j t) ≤ _
  calc
    _ ≤ ∑ j, queryWeight μ j * ∑ t, p t * (3 * (g j t + d j t + l j t)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h j t) (hsign.nonneg t))
          (query_nonneg hμ j)
    _ = 3 * ((∑ j, queryWeight μ j * ∑ t, p t * g j t) + proxyLoss ρ μ p tag Alice Y +
        bitLoss ρ μ p tag Alice Bob) := by
      simp only [proxyLoss, bitLoss, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by
        dsimp only [d, l]
        ring
    _ ≤ _ := by linarith

omit [Fintype A] [Fintype B] in
/-- The original-space projective measurements and all three bounds of the one-bit test. -/
def BitBounds (ρ : Density) (code : Finset (X → S)) (μ : Finset X → ℝ) (p : T → ℝ)
    (tag : T → S → Bool) (Alice : Finset X → POVM (X → S) ι)
    (Bob : X → T → POVM Bool κ) (K δ : ℝ) : Prop :=
  ∃ (P : POVM (X → S) ι) (Q : POVM (X → S) κ),
    EndToEnd.IsProjPOVM P ∧ EndToEnd.IsProjPOVM Q ∧
      (∀ w ∉ code, P.effect w = 0) ∧ (∀ w ∉ code, Q.effect w = 0) ∧
      pointBitLoss ρ p tag P Bob ≤ K * δ ∧ prob ρ P Q (· ≠ ·) ≤ K * δ ∧
        ∑ B, μ B * prob ρ (Alice B) Q (fun g w => ∃ x ∈ B, g x ≠ w x) ≤ K * δ

omit [Fintype A] [Fintype B] in
/-- Recovery from one-bit answers for every block law covered by the block theorem. -/
theorem soundness [Nonempty S] {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {code : Finset (X → S)} {allowed : Finset X → (X → S) → Prop} {μ : Finset X → ℝ} {χ R : ℝ}
    (h : ExtendedBlock.Hyp code allowed μ χ R) (Alice : Finset X → POVM (X → S) ι)
    (Bob : X → T → POVM Bool κ)
    (hLegal : ∀ B, μ B ≠ 0 → ∀ g, ¬allowed B g → (Alice B).effect g = 0)
    {p : T → ℝ} {tag : T → S → Bool} (hsign : SignLaw p tag) :
    BitBounds ρ code μ p tag Alice Bob (12 * EndToEnd.blockConstant R + 9)
      (bitLoss ρ μ p tag Alice Bob) := by
  obtain ⟨Y, hsignY, hY⟩ := exists_symbol_predictor hρ h.pair Alice Bob hsign
  obtain ⟨P, Q, hP, hQ, hPs, hQs, h1, h2, h3⟩ :=
    MixedBlock.soundness hρ hρ1 h Alice Y hLegal
  let δ := bitLoss ρ μ p tag Alice Bob
  let py := MixedBlock.loss ρ μ Alice Y
  have hδ : 0 ≤ δ := sum_nonneg fun j _ => mul_nonneg (query_nonneg h.pair j)
    (sum_nonneg fun t _ => mul_nonneg (hsign.nonneg t) (prob_nonneg hρ _ _ _))
  have hk : 0 ≤ EndToEnd.blockConstant R := by
    unfold EndToEnd.blockConstant EndToEnd.boostConstant Tensor.K1
    positivity [EndToEnd.accuracyRadius_pos h.one_le_R]
  have hf := final_bit_comparison hρ h.pair Alice Bob Y P hsign
  have hf' : pointBitLoss ρ p tag P Bob ≤ 3 * ((∑ x, prob ρ P (Y x) (fun w y => w x ≠ y) /
      Fintype.card X) + 2 * δ + δ) := by
    change _ ≤ 3 * ((∑ x, prob ρ P (Y x) (fun w y => w x ≠ y) / Fintype.card X) +
      proxyLoss ρ μ p tag Alice Y + δ) at hf
    linarith
  exact ⟨P, Q, hP, hQ, hPs, hQs, (Tensor.bit_constants hk hδ
    (show py / 2 ≤ 2 * δ by change py ≤ 4 * δ at hY; linarith) h1 h2 h3 hf').2⟩

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] [Fintype A] [Fintype B] in
/-- **One-bit answers, source Corollary 5.3.** The recovered polynomial measurements are
projective on the original spaces, with constant `12 K_R + 9` on the original bit test. -/
theorem line_soundness {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) (hm : 1 ≤ m)
    (hq : 2 * d + 1 ≤ Fintype.card F) (R : ℝ) (hR : 1 ≤ R)
    (hcl : EndToEnd.Classical (EndToEnd.code F m d) EndToEnd.lineLaw R)
    (Alice : Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : (Fin m → F) → T → POVM Bool κ)
    (hLegal : ∀ B, EndToEnd.lineLaw B ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) B g →
      (Alice B).effect g = 0)
    {p : T → ℝ} {tag : T → F → Bool} (hsign : SignLaw p tag) :
    BitBounds ρ (EndToEnd.code F m d) EndToEnd.lineLaw p tag Alice Bob
      (12 * EndToEnd.blockConstant R + 9) (bitLoss ρ EndToEnd.lineLaw p tag Alice Bob) :=
  soundness hρ hρ1 (MixedBlock.hyp_of_blockHyp (EndToEnd.lineHyp hm hq hR hcl))
    Alice Bob hLegal hsign

end FinalComparison

end Papers.LowTotalDegree.OneBitAnswers
