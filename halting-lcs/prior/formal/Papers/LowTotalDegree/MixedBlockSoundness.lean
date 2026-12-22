module

public import Papers.LowTotalDegree.MixedBlockEvents
public import Papers.LowTotalDegree.MixedFinalization
import Mathlib.Tactic

/-! Density-matrix block soundness and its specialization to affine lines. -/

@[expose] public section

namespace Papers.LowTotalDegree.MixedBlock

open Matrix Finset Cslib.PCP Cslib.Quantum Comparison StrategyMatrix FilterIteration EndToEnd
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
        prob ρ M N (fun a b => f a ≠ b) := by
  rw [prob, ← MixedDensity.column_event hρ]
  refine sum_congr rfl fun i _ => ?_
  have he := rectLoss_eq_pr (Dilation.hs (MixedDensity.column hρ i)) (mapOutcome f M) N
  rw [pr_mapOutcome_left, coeff_hs] at he
  exact he

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
private theorem loss_eval {S : Type} [Fintype S] [DecidableEq S] {ρ : D}
    (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM B κ) (f : A → S) (g : B → S) :
    MixedRounding.lossSum (MixedDensity.column hρ)
      (grp (fun a (_ : Unit) => f a) M.effect ()) (grp (fun b (_ : Unit) => g b)
        (transposePOVM N).effect ()) = prob ρ M N (fun a b => f a ≠ g b) := by
  rw [prob, ← MixedDensity.column_event hρ]
  refine sum_congr rfl fun i _ => ?_
  have he := BlockFinalization.evalLoss_eq_strategy
    (Dilation.hs (MixedDensity.column hρ i)) M N f g
  rw [coeff_hs] at he
  exact he

omit [Fintype A] [Fintype B] in
private theorem whole_block_prob {ρ : D} (hρ : ρ.PosSemidef) (code : Finset (X → S))
    (μ : Finset X → ℝ) (Alice : Finset X → POVM (X → S) ι) (Q : POVM {p // p ∈ code} κ) :
    (∑ i, RectangularRounding.wholeBlockLoss μ (fun b => (Alice b).effect)
      (fun g x => g x) (fun (p : {p // p ∈ code}) x => p.1 x) (MixedDensity.column hρ i)
      (transposePOVM Q).effect) =
    ∑ b, μ b * prob ρ (Alice b) (extendOutcomes code Q) (fun g w => ∃ x ∈ b, g x ≠ w x) := by
  classical
  simp only [RectangularRounding.wholeBlockLoss, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [prob, ← MixedDensity.column_event hρ]
  refine congrArg (fun t => μ b * t) (sum_congr rfl fun i _ => ?_)
  change _ = pr (Dilation.hs (MixedDensity.column hρ i)) (Alice b) (mapOutcome Subtype.val Q) _
  rw [pr_mapOutcome_right, pr_trace]
  refine sum_congr rfl fun g _ => sum_congr rfl fun p _ => ?_
  by_cases he : ∃ x ∈ b, g x ≠ p.1 x
  · simp only [he, ite_true, coeff_hs, transposePOVM]
    rw [Matrix.trace_mul_comm ((MixedDensity.column hρ i)ᴴ)]
  · simp only [he, ite_false]

/-- The mixed-state block theorem, with the same constant and projective measurements on the
original spaces. The local answer sets may strictly contain the global codeword restrictions. -/
theorem block {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {code : Finset (X → S)} {allowed : Finset X → (X → S) → Prop} {μ : Finset X → ℝ}
    {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (game : TwoProverGame (Finset X) X (X → S) S) (hGame : IsBlockGame μ game)
    (Alice : Finset X → POVM (X → S) ι) (Bob : X → POVM S κ)
    (hLegal : ∀ b, μ b ≠ 0 → ∀ g, ¬allowed b g → (Alice b).effect g = 0) :
    ThreeBounds ρ code μ Alice Bob (blockConstant R) (loss ρ μ Alice Bob) := by
  classical
  obtain ⟨Q, hQ⟩ := density_predictor hρ hρ1 h game hGame Alice Bob hLegal
  let _ : Nonempty {w // w ∈ code} := ⟨⟨h.nonempty.choose, h.nonempty.choose_spec⟩⟩
  let Z := MixedDensity.column hρ
  let E := fun b => (Alice b).effect
  let N := fun x => (transposePOVM (Bob x)).effect
  let loc (g : X → S) (x : X) := g x
  let ev (p : {p // p ∈ code}) (x : X) := p.1 x
  let δ := loss ρ μ Alice Bob
  have hδeq : (∑ j : Finset X × X, queryWeight μ j * MixedRounding.lossSum Z
      (grp loc (E j.1) j.2) (N j.2)) = δ := by
    unfold δ loss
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
      (grp loc (E j.1) j.2) (grp ev (transposePOVM Q).effect j.2)) ≤ boostConstant R * δ := by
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
  obtain ⟨P', Q', hP', hQ', hr₁, hr₂, hr₃⟩ := MixedRounding.finalize_mixed h.pair hE loc ev
    h.chi_nonneg h.chi_le Subtype.val_injective hGlob hLoc hB Z hn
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
        prob ρ P (Bob x) (fun w b => w x ≠ b) := by
      change _ = prob ρ (mapOutcome Subtype.val PL) (Bob x) _
      rw [prob, ← MixedDensity.column_event hρ]
      simp_rw [pr_mapOutcome_left, MixedDensity.column_event]
      exact loss_left hρ PL (Bob x) (fun p => p.1 x)
    rw [← left_marginal h.pair]
    simpa only [he, blockConstant] using hr₁
  · have he : MixedRounding.lossSum Z P' Q' = prob ρ P Q (fun p q => p ≠ q) := by
      change _ = prob ρ (mapOutcome Subtype.val PL) (mapOutcome Subtype.val QR) _
      rw [prob, ← MixedDensity.column_event hρ]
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

/-- The density-matrix block theorem directly from the sampling and decoding hypotheses. -/
theorem soundness {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {code : Finset (X → S)} {allowed : Finset X → (X → S) → Prop} {μ : Finset X → ℝ}
    {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (Alice : Finset X → POVM (X → S) ι) (Bob : X → POVM S κ)
    (hLegal : ∀ b, μ b ≠ 0 → ∀ g, ¬allowed b g → (Alice b).effect g = 0) :
    ThreeBounds ρ code μ Alice Bob (blockConstant R) (loss ρ μ Alice Bob) :=
  block hρ hρ1 h (canonicalGame h.pair) (canonicalGame_isBlockGame h.pair) Alice Bob hLegal

omit [Fintype A] [Fintype B] [Fintype S] in
/-- Bridge from the original restricted-answer code interface. -/
theorem hyp_of_blockHyp {code : Finset (X → S)} {μ : Finset X → ℝ} {χ R : ℝ}
    (h : EndToEnd.BlockHyp code μ χ R) : ExtendedBlock.Hyp code (EndToEnd.Legal code) μ χ R :=
  ⟨h.pair, h.nonempty, fun _ _ p hp => ⟨p, hp, fun _ _ => rfl⟩, h.chi_nonneg, h.chi_le,
    h.agree, h.one_le_R, h.classical⟩

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] [Fintype A] [Fintype B] in
/-- Mixed-state affine-line soundness with the same constant and classical decoding input. -/
theorem line_soundness {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) (hm : 1 ≤ m)
    (hq : 2 * d + 1 ≤ Fintype.card F) (R : ℝ) (hR : 1 ≤ R)
    (hcl : EndToEnd.Classical (code F m d) lineLaw R)
    (G : TwoProverGame (Finset (Fin m → F)) (Fin m → F) ((Fin m → F) → F) F)
    (hG : IsBlockGame lineLaw G)
    (Alice : Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : (Fin m → F) → POVM F κ)
    (hLegal : ∀ b, lineLaw b ≠ 0 → ∀ g, ¬EndToEnd.Legal (code F m d) b g →
      (Alice b).effect g = 0) :
    ThreeBounds ρ (code F m d) lineLaw Alice Bob (blockConstant R)
      (loss ρ lineLaw Alice Bob) :=
  block hρ hρ1 (hyp_of_blockHyp (lineHyp hm hq hR hcl)) G hG Alice Bob hLegal

end Papers.LowTotalDegree.MixedBlock
