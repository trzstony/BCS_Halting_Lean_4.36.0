module

public import Papers.LowTotalDegree.MixedBlockEvents
public import Papers.LowTotalDegree.BCSHalting.SharpDecodedPredictor
public import Papers.LowTotalDegree.MixedFinalization
import Mathlib.Tactic

/-! Section 6: the revised block bound in the three original mixed-state experiments. -/

@[expose] public section

namespace Papers.LowTotalDegree.BCSHalting

open MixedBlock
open Matrix Finset RevisedTensor Cslib.PCP Cslib.Quantum Comparison StrategyMatrix
open FilterIteration EndToEnd
open _root_.Papers.LowTotalDegree.Filter
open scoped ComplexOrder

variable {X S ι κ A B : Type}
  [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

local notation "D" => Matrix (ι × κ) (ι × κ) ℂ

omit [DecidableEq S] [Fintype S] [Fintype X] [DecidableEq X] in
private theorem left_marginal {μ : Finset X → ℝ} [Fintype X] [DecidableEq X]
    (hμ : IsPairLaw μ) (f : X → ℝ) :
    ∑ j : Finset X × X, queryWeight μ j * f j.2 = ∑ x, f x / Fintype.card X := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change (∑ T, queryWeight μ (T, x) * f x) = _
  rw [← Finset.sum_mul, show (∑ T, queryWeight μ (T, x)) = 1 / Fintype.card X
    from hμ.marginal_eq x]
  ring

omit [Fintype A] [Fintype B] [DecidableEq S] [Fintype S] [Fintype X] [DecidableEq X] in
private theorem loss_left {A : Type} [Fintype A] {S : Type} [Fintype S] [DecidableEq S]
    {ρ : D} (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM S κ) (f : A → S) :
    MixedRounding.lossSum (MixedDensity.column hρ)
      (grp (fun a (_ : Unit) => f a) M.effect ()) (transposePOVM N).effect =
        MixedBlock.prob ρ M N (fun a b => f a ≠ b) := by
  rw [MixedBlock.prob, ← MixedDensity.column_event hρ]
  refine sum_congr rfl fun i _ => ?_
  have he := rectLoss_eq_pr (Dilation.hs (MixedDensity.column hρ i)) (mapOutcome f M) N
  rw [pr_mapOutcome_left, coeff_hs] at he
  exact he

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
private theorem loss_eval {S : Type} [Fintype S] [DecidableEq S] {ρ : D}
    (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM B κ) (f : A → S) (g : B → S) :
    MixedRounding.lossSum (MixedDensity.column hρ)
      (grp (fun a (_ : Unit) => f a) M.effect ()) (grp (fun b (_ : Unit) => g b)
        (transposePOVM N).effect ()) = MixedBlock.prob ρ M N (fun a b => f a ≠ g b) := by
  rw [MixedBlock.prob, ← MixedDensity.column_event hρ]
  refine sum_congr rfl fun i _ => ?_
  have he := BlockFinalization.evalLoss_eq_strategy
    (Dilation.hs (MixedDensity.column hρ i)) M N f g
  rw [coeff_hs] at he
  exact he

omit [Fintype A] [Fintype B] in
private theorem whole_block_prob {ρ : D} (hρ : ρ.PosSemidef) (code : Finset (X → S))
    (μ : Finset X → ℝ) (Alice : Finset X → POVM (X → S) ι)
    (Q : POVM {p // p ∈ code} κ) :
    (∑ i, RectangularRounding.wholeBlockLoss μ (fun b => (Alice b).effect)
      (fun g x => g x) (fun (p : {p // p ∈ code}) x => p.1 x) (MixedDensity.column hρ i)
      (transposePOVM Q).effect) =
    ∑ b, μ b * MixedBlock.prob ρ (Alice b) (extendOutcomes code Q)
      (fun g w => ∃ x ∈ b, g x ≠ w x) := by
  classical
  simp only [RectangularRounding.wholeBlockLoss, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [MixedBlock.prob, ← MixedDensity.column_event hρ]
  refine congrArg (fun t => μ b * t) (sum_congr rfl fun i _ => ?_)
  change _ = pr (Dilation.hs (MixedDensity.column hρ i)) (Alice b) (mapOutcome Subtype.val Q) _
  rw [pr_mapOutcome_right, pr_trace]
  refine sum_congr rfl fun g _ => sum_congr rfl fun p _ => ?_
  by_cases he : ∃ x ∈ b, g x ≠ p.1 x
  · simp only [he, ite_true, coeff_hs, transposePOVM]
    rw [Matrix.trace_mul_comm ((MixedDensity.column hρ i)ᴴ)]
  · simp only [he, ite_false]

/-- Constant in the revised manuscript, with no dependence on the dimensions. -/
noncomputable def sharpBlockConstant (R : ℝ) : ℝ := 256 * (1 + (1 + R) * ((2 : ℝ) ^ 122))

open scoped Classical in
theorem sharp_density_table [Nonempty S] {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {μ : Finset X → ℝ} (hpair : IsPairLaw μ)
    (Alice : Finset X → POVM (X → S) ι) (Bob : X → POVM S κ)
    (tag : Finset X → (X → S) → X → S)
    (hlocal : ∀ s, μ s ≠ 0 → ∀ z ∈ s, ∀ g k, tag s g z ≠ tag s k z →
      ((s.filter fun x => tag s g x = tag s k x).card : ℝ) ≤ ((s.card : ℝ) - 1) / 2)
    (htag : ∀ s, μ s ≠ 0 → ∀ g, (Alice s).effect g ≠ 0 → tag s g = g) :
    ∃ Q : POVM (X → S) κ,
      (∑ j : Finset X × X, queryWeight μ j *
        MixedBlock.prob ρ (Alice j.1) Q (fun g p => g j.2 ≠ p j.2)) ≤
        (2 : ℝ) ^ 122 * MixedBlock.loss ρ μ Alice Bob := by
  let Z := MixedDensity.column hρ
  have hn : ((MixedPurification.stack Z)ᴴ * MixedPurification.stack Z).trace.re = 1 := by
    rw [MixedPurification.stack_pair, trace_sum, (MixedDensity.column_trace hρ).trans hρ1]
    exact Complex.one_re
  have hLift (s) (hs : μ s ≠ 0) (g)
      (hg : (MixedPurification.lift (e := ι × κ) (Alice s)).effect g ≠ 0) : tag s g = g := by
    refine htag s hs g (fun h => hg ?_)
    simp [MixedPurification.lift, h]
  obtain ⟨Q, hQ⟩ := sharp_tagged_table_prediction hpair tag hlocal _ hn
    (fun s => MixedPurification.lift (Alice s)) Bob hLift
  exact ⟨Q, by
    simpa only [MixedPurification.pr_stack, Z, MixedDensity.column_event, MixedBlock.prob,
      MixedBlock.loss] using hQ⟩

set_option maxHeartbeats 350000 in
-- Legalizing unused answer labels does not change any physical game event.
open scoped Classical in
theorem sharp_density_table_legal [Nonempty S] {ρ : D} (hρ : ρ.PosSemidef)
    (hρ₁ : ρ.trace = 1) {μ : Finset X → ℝ} (hpair : IsPairLaw μ)
    {allowed : Finset X → (X → S) → Prop}
    (default : X → S) (hdefault : ∀ b, μ b ≠ 0 → allowed b default)
    (hcollision : ∀ b, μ b ≠ 0 → ∀ g k, allowed b g → allowed b k →
      (∃ z ∈ b, g z ≠ k z) →
        ((b.filter fun x => g x = k x).card : ℝ) ≤ ((b.card : ℝ) - 1) / 2)
    (Alice : Finset X → POVM (X → S) ι) (Bob : X → POVM S κ)
    (hLegal : ∀ b, μ b ≠ 0 → ∀ g, ¬allowed b g → (Alice b).effect g = 0) :
    ∃ Q : POVM (X → S) κ,
      (∑ j : Finset X × X, queryWeight μ j *
        MixedBlock.prob ρ (Alice j.1) Q (fun g p => g j.2 ≠ p j.2)) ≤
        (2 : ℝ) ^ 122 * MixedBlock.loss ρ μ Alice Bob := by
  classical
  let tag (b : Finset X) (g : X → S) := if allowed b g then g else default
  have htag (b : Finset X) (hb : μ b ≠ 0) (g : X → S) : allowed b (tag b g) := by
    by_cases hg : allowed b g
    · simp [tag, hg]
    · simpa [tag, hg] using hdefault b hb
  refine sharp_density_table hρ hρ₁ hpair Alice Bob tag ?_ ?_
  · intro b hb z hz g k hne
    exact hcollision b hb (tag b g) (tag b k) (htag b hb g) (htag b hb k) ⟨z, hz, hne⟩
  · intro b hb g hg
    have he : allowed b g := not_not.mp fun hn => hg (hLegal b hb g hn)
    simp [tag, he]

open scoped Classical in
theorem sharp_density_predictor {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {code : Finset (X → S)} {allowed : Finset X → (X → S) → Prop} {μ : Finset X → ℝ}
    {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (Alice : Finset X → POVM (X → S) ι) (Bob : X → POVM S κ)
    (hLegal : ∀ b, μ b ≠ 0 → ∀ g, ¬allowed b g → (Alice b).effect g = 0) :
    ∃ Q : POVM {p // p ∈ code} κ,
      (∑ j : Finset X × X, queryWeight μ j *
        MixedBlock.prob ρ (Alice j.1) Q (fun g p => g j.2 ≠ p.1 j.2)) ≤
        ((1 + R) * ((2 : ℝ) ^ 122)) * MixedBlock.loss ρ μ Alice Bob := by
  let Z := MixedDensity.column hρ
  have hn : ((MixedPurification.stack Z)ᴴ * MixedPurification.stack Z).trace.re = 1 := by
    rw [MixedPurification.stack_pair, trace_sum, (MixedDensity.column_trace hρ).trans hρ1]
    exact Complex.one_re
  have hLift (b) (hb : μ b ≠ 0) (g) (hg : ¬allowed b g) :
      (MixedPurification.lift (e := ι × κ) (Alice b)).effect g = 0 := by
    simp [MixedPurification.lift, hLegal b hb g hg]
  obtain ⟨Q, hQ⟩ :=
    sharp_decoded_predictor h _ hn (fun b => MixedPurification.lift (Alice b)) Bob hLift
  exact ⟨Q, by
    simpa only [MixedPurification.pr_stack, Z, MixedDensity.column_event, MixedBlock.prob,
      MixedBlock.loss] using hQ⟩

/-- The mixed-state block theorem, with the revised constant and projective measurements on the
original spaces. The local answer sets may strictly contain the global codeword restrictions. -/
theorem sharp_block {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {code : Finset (X → S)} {allowed : Finset X → (X → S) → Prop} {μ : Finset X → ℝ}
    {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (Alice : Finset X → POVM (X → S) ι) (Bob : X → POVM S κ)
    (hLegal : ∀ b, μ b ≠ 0 → ∀ g, ¬allowed b g → (Alice b).effect g = 0) :
    ThreeBounds ρ code μ Alice Bob (sharpBlockConstant R) (MixedBlock.loss ρ μ Alice Bob) := by
  classical
  obtain ⟨Q, hQ⟩ := sharp_density_predictor hρ hρ1 h Alice Bob hLegal
  let _ : Nonempty {w // w ∈ code} := ⟨⟨h.nonempty.choose, h.nonempty.choose_spec⟩⟩
  let Z := MixedDensity.column hρ
  let E := fun b => (Alice b).effect
  let N := fun x => (transposePOVM (Bob x)).effect
  let loc (g : X → S) (x : X) := g x
  let ev (p : {p // p ∈ code}) (x : X) := p.1 x
  let δ := MixedBlock.loss ρ μ Alice Bob
  have hδeq : (∑ j : Finset X × X, queryWeight μ j * MixedRounding.lossSum Z
      (grp loc (E j.1) j.2) (N j.2)) = δ := by
    unfold δ MixedBlock.loss
    exact sum_congr rfl fun j _ => congrArg (queryWeight μ j * ·)
      (loss_left hρ (Alice j.1) (Bob j.2) (fun g => g j.2))
  have hδ : 0 ≤ δ := by
    rw [← hδeq]
    refine sum_nonneg fun j _ => mul_nonneg (query_nonneg h.pair j) ?_
    exact MixedRounding.lossSum_nonneg Z
      ⟨(mapOutcome (fun g : X → S => g j.2) (Alice j.1)).posSemidef,
        (mapOutcome (fun g : X → S => g j.2) (Alice j.1)).sum_effect⟩
      ⟨(transposePOVM (Bob j.2)).posSemidef, (transposePOVM (Bob j.2)).sum_effect⟩
  have hr : (∑ j : Finset X × X, queryWeight μ j * MixedRounding.lossSum Z
      (grp loc (E j.1) j.2) (grp ev (transposePOVM Q).effect j.2)) ≤
      ((1 + R) * ((2 : ℝ) ^ 122)) * δ := by
    refine (le_of_eq ?_).trans hQ
    exact sum_congr rfl fun j _ => congrArg (queryWeight μ j * ·)
      (loss_eval hρ (Alice j.1) Q (fun g => g j.2) (fun p => p.1 j.2))
  have hE (b) : IsPOVM (E b) := ⟨(Alice b).posSemidef, (Alice b).sum_effect⟩
  have hB (x) : IsPOVM (N x) := ⟨(transposePOVM (Bob x)).posSemidef,
    (transposePOVM (Bob x)).sum_effect⟩
  have hGlob b (p q : {p // p ∈ code}) hb hd :=
    h.agree b hb p.1 q.1 (h.containsCode b hb _ p.2) (h.containsCode b hb _ q.2) hd
  have hLoc b g (p : {p // p ∈ code}) x hb (hnz : E b g ≠ 0) hx hd := by
    have hg : allowed b g := not_not.mp fun ha => hnz (hLegal b hb g ha)
    exact h.agree b hb g p.1 hg (h.containsCode b hb _ p.2) ⟨x, hx, hd⟩
  have hn : (MixedRounding.rightDensity Z).trace = 1 := by
    rw [MixedRounding.rightDensity, trace_sum]
    exact (MixedDensity.column_trace hρ).trans hρ1
  obtain ⟨P', Q', hP', hQ', hr₁, hr₂, hr₃⟩ :=
    MixedRounding.finalize_mixed h.pair hE loc ev h.chi_nonneg h.chi_le
      Subtype.val_injective hGlob hLoc hB Z hn
    ⟨(transposePOVM Q).posSemidef, (transposePOVM Q).sum_effect⟩ hδ hδeq hr
  let PL : POVM {p // p ∈ code} ι :=
    ⟨P', (ResidualBoost.projMeas_isPOVM hP').1, hP'.2⟩
  let QR : POVM {p // p ∈ code} κ :=
    transposePOVM ⟨Q', (ResidualBoost.projMeas_isPOVM hQ').1, hQ'.2⟩
  have hPL : IsProjPOVM PL := fun p => (hP'.1 p).2
  have hQR : IsProjPOVM QR := by
    intro p
    change (Q' p)ᵀ * (Q' p)ᵀ = (Q' p)ᵀ
    rw [← Matrix.transpose_mul, (hQ'.1 p).2]
  let P := extendOutcomes code PL
  let Q := extendOutcomes code QR
  refine ⟨P, Q, extendOutcomes_isProj _ _ hPL, extendOutcomes_isProj _ _ hQR,
    extendOutcomes_zero _ _, extendOutcomes_zero _ _, ?_, ?_, ?_⟩
  · have he (x : X) : MixedRounding.lossSum Z (grp ev P' x) (N x) =
        MixedBlock.prob ρ P (Bob x) (fun w b => w x ≠ b) := by
      change _ = MixedBlock.prob ρ (mapOutcome Subtype.val PL) (Bob x) _
      rw [MixedBlock.prob, ← MixedDensity.column_event hρ]
      simp_rw [pr_mapOutcome_left, MixedDensity.column_event]
      exact loss_left hρ PL (Bob x) (fun p => p.1 x)
    rw [← left_marginal h.pair]
    simpa only [he, sharpBlockConstant, δ] using hr₁
  · have he : MixedRounding.lossSum Z P' Q' = MixedBlock.prob ρ P Q (fun p q => p ≠ q) := by
      change _ = MixedBlock.prob ρ (mapOutcome Subtype.val PL) (mapOutcome Subtype.val QR) _
      rw [MixedBlock.prob, ← MixedDensity.column_event hρ]
      simp_rw [pr_mapOutcome, Subtype.val_injective.ne_iff]
      refine sum_congr rfl fun i _ => ?_
      change rectLoss (Z i) PL.effect Q' = pr (Dilation.hs (Z i)) PL QR (fun p q => p ≠ q)
      have hh := rectLoss_eq_pr_transposed (Dilation.hs (Z i)) PL
        (⟨Q', (ResidualBoost.projMeas_isPOVM hQ').1, hQ'.2⟩ : POVM {p // p ∈ code} κ)
      rwa [coeff_hs] at hh
    exact he ▸ hr₂
  · have hT : (transposePOVM QR).effect = Q' := by
      funext p
      exact transpose_transpose _
    have he := whole_block_prob hρ code μ Alice QR
    rw [hT] at he
    exact he ▸ hr₃

end Papers.LowTotalDegree.BCSHalting
