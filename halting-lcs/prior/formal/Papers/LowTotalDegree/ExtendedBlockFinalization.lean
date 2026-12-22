module

public import Papers.LowTotalDegree.ExtendedBlockPreparation
public import Papers.LowTotalDegree.RectangularRounding
public import Papers.LowTotalDegree.StrategyOutcomes
public import Papers.LowTotalDegree.GameBridge
import Mathlib.Tactic

/-! The Section 6 conclusions as literal cslib game probabilities on the original strategy. -/

@[expose] public section

namespace Papers.LowTotalDegree.ExtendedBlock.Finalization

open Matrix Finset Cslib.Quantum Cslib.PCP EndToEnd StrategyMatrix Comparison
open _root_.Papers.LowTotalDegree.Dilation
open _root_.Papers.LowTotalDegree.Filter
open scoped MatrixOrder ComplexOrder

variable {Z S ι κ C : Type} [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype C]

private theorem effects_povm (M : POVM C ι) : IsPOVM M.effect := ⟨M.posSemidef, M.sum_effect⟩

private def pack {P : C → Matrix ι ι ℂ} (hP : IsProjMeas P) : POVM C ι where
  effect := P
  posSemidef := (ResidualBoost.projMeas_isPOVM hP).1
  sum_effect := hP.2

private theorem pack_proj {P : C → Matrix ι ι ℂ} (hP : IsProjMeas P) : IsProjPOVM (pack hP) :=
  fun i => (hP.1 i).2

private theorem transpose_proj {M : POVM C ι} (hM : IsProjPOVM M) :
    IsProjPOVM (transposePOVM M) := by
  intro i
  change (M.effect i)ᵀ * (M.effect i)ᵀ = (M.effect i)ᵀ
  rw [← Matrix.transpose_mul, hM i]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem coeff_trace_one {ψ : EuclideanSpace ℂ (ι × κ)} (hψ : ‖ψ‖ = 1) :
    ((coeff ψ)ᴴ * coeff ψ).trace = 1 := by
  have h := hs_norm_sq (coeff ψ)
  rw [hs_coeff, hψ, one_pow] at h
  have hp := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (coeff ψ)).trace_nonneg).2
  exact Complex.ext h.symm hp.symm

omit [DecidableEq S] [Fintype S] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  [Fintype C] in
private theorem weighted_point {μ : Finset Z → ℝ} (hμ : IsPairLaw μ) (f : Z → ℝ) :
    ∑ j : Finset Z × Z, FilterIteration.queryWeight μ j * f j.2 =
      ∑ x, f x / Fintype.card Z := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change (∑ T, FilterIteration.queryWeight μ (T, x) * f x) = _
  rw [← Finset.sum_mul, show (∑ T, FilterIteration.queryWeight μ (T, x)) =
    1 / Fintype.card Z from hμ.marginal_eq x]
  ring

open scoped Classical in
private theorem event_prob {A B : Type} [Fintype A] [Fintype B]
    (ψ : EuclideanSpace ℂ (ι × κ)) (P : POVM A ι) (Q : POVM B κ) (bad : A → B → Prop) :
    pr ψ P Q bad = ∑ a, ∑ b, if bad a b then
      (P.effect a * coeff ψ * (transposePOVM Q).effect b * (coeff ψ)ᴴ).trace.re else 0 := by
  classical
  unfold pr
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : bad a b
  · rw [ite_eq_left h, ite_eq_left h, prob_trace, trace_mul_comm (coeff ψ)ᴴ]
    simp only [transposePOVM, Matrix.mul_assoc]
  · simp [h]

private theorem grouped_transpose {A : Type} [Fintype A] (f : A → S) (Q : POVM A κ) :
    (transposePOVM (mapOutcome f Q)).effect =
      grp (fun a (_ : Unit) => f a) (transposePOVM Q).effect () := by
  funext y
  change (∑ a ∈ univ.filter (fun a => f a = y), Q.effect a)ᵀ =
    ∑ a ∈ univ.filter (fun a => f a = y), (Q.effect a)ᵀ
  rw [Matrix.transpose_sum]

/-- Evaluation loss for the input predictor as a literal probability on the input strategy. -/
theorem evalLoss_eq_strategy {A B : Type} [Fintype A] [Fintype B]
    (ψ : EuclideanSpace ℂ (ι × κ)) (P : POVM A ι) (Q : POVM B κ)
    (f : A → S) (g : B → S) :
    RectangularRounding.loss (coeff ψ) (mapOutcome f P).effect
      (grp (fun b (_ : Unit) => g b) (transposePOVM Q).effect ()) =
      pr ψ P Q (fun a b => f a ≠ g b) := by
  rw [← grouped_transpose g Q]
  change StrategyMatrix.rectLoss (coeff ψ) (mapOutcome f P).effect
    (transposePOVM (mapOutcome g Q)).effect = _
  rw [rectLoss_eq_pr, pr_mapOutcome]

/-- The complete cslib conclusion, given a complete codeword predictor of the advertised
evaluation error on the original strategy. No padding or compression of the rounded
projective effects is used. -/
theorem threeBounds_of_predictor {code : Finset (Z → S)} {μ : Finset Z → ℝ} {χ R K₁ : ℝ}
    {allowed : Finset Z → (Z → S) → Prop} (hC : Hyp code allowed μ χ R)
    {game : TwoProverGame (Finset Z) Z (Z → S) S}
    (hgame : IsBlockGame μ game)
    (St : QuantumStrategy (Finset Z) Z (Z → S) S ι κ) (hlegal : Legal allowed μ St)
    (Q : POVM {w // w ∈ code} κ)
    (hr : (∑ j : Finset Z × Z, FilterIteration.queryWeight μ j *
      pr St.state (St.alice j.1) Q (fun g w => g j.2 ≠ w.val j.2)) ≤
        K₁ * (1 - game.quantumWinProb St)) :
    ThreeBounds code μ St (256 * (1 + K₁)) (1 - game.quantumWinProb St) := by
  classical
  let _ : Nonempty {w // w ∈ code} :=
    ⟨⟨hC.nonempty.choose, hC.nonempty.choose_spec⟩⟩
  let X := coeff St.state
  let E := fun T => (St.alice T).effect
  let B := fun x => (transposePOVM (St.bob x)).effect
  let f := fun (g : Z → S) (x : Z) => g x
  let ev := fun (w : {w // w ∈ code}) (x : Z) => w.val x
  let δ := 1 - game.quantumWinProb St
  have hE : ∀ T, IsPOVM (E T) := fun T => effects_povm (St.alice T)
  have hB : ∀ x, IsPOVM (B x) := fun x => effects_povm (transposePOVM (St.bob x))
  have hlw (w : {w // w ∈ code}) (T : Finset Z) (hT : μ T ≠ 0) : allowed T w.val :=
    hC.containsCode T hT w.val w.property
  have hgameLoss := block_loss_eq hC.pair hgame St
  have hAB : (∑ j : Finset Z × Z, FilterIteration.queryWeight μ j *
      RectangularRounding.loss X (grp f (E j.1) j.2) (B j.2)) = δ := by
    rw [Fintype.sum_prod_type]
    change _ = 1 - game.quantumWinProb St
    rw [hgameLoss]
    refine sum_congr rfl fun T _ => sum_congr rfl fun x _ => ?_
    have h := rectLoss_eq_pr St.state (mapOutcome (fun g : Z → S => g x) (St.alice T)) (St.bob x)
    rw [pr_mapOutcome_left] at h
    change RectangularRounding.loss X (grp f (E T) x) (B x) = _ at h
    rw [h]
    simp only [FilterIteration.queryWeight, mul_div_assoc]
  have hδ : 0 ≤ δ := by
    rw [← hAB]
    exact sum_nonneg fun j _ => mul_nonneg (FilterIteration.query_nonneg hC.pair j)
      (RectangularRounding.loss_nonneg X
        (effects_povm (mapOutcome (fun g : Z → S => g j.2) (St.alice j.1))) (hB j.2))
  have hr' : RectangularRounding.evalLoss (FilterIteration.queryWeight μ) Prod.snd
      (fun j => grp f (E j.1) j.2) ev X (transposePOVM Q).effect ≤ K₁ * δ := by
    refine le_trans (le_of_eq ?_) hr
    refine sum_congr rfl fun j _ => congrArg (FilterIteration.queryWeight μ j * ·) ?_
    exact evalLoss_eq_strategy St.state (St.alice j.1) Q (fun g => g j.2) (fun w => w.val j.2)
  have hGlob T (i j : {w // w ∈ code}) hT hne :=
    hC.agree T hT i.val j.val (hlw i T hT) (hlw j T hT) hne
  have hloc T g (w : {w // w ∈ code}) x hT (hnz : E T g ≠ 0) hx hbad := by
    have hlg : allowed T g := by
      by_contra h
      exact hnz (hlegal T hT g h)
    exact hC.agree T hT g w.val hlg (hlw w T hT) ⟨x, hx, hbad⟩
  obtain ⟨P', Q', hP', hQ', h1, h2, h3⟩ := RectangularRounding.finalize hC.pair hE f ev
    hC.chi_nonneg hC.chi_le Subtype.val_injective hGlob hloc hB X (coeff_trace_one St.norm_state)
    (effects_povm (transposePOVM Q)) hδ hAB hr'
  let PL := pack hP'
  let QR := transposePOVM (pack hQ')
  let Pext := extendOutcomes code PL
  let Qext := extendOutcomes code QR
  refine ⟨Pext, Qext, extendOutcomes_isProj _ _ (pack_proj hP'),
    extendOutcomes_isProj _ _ (transpose_proj (pack_proj hQ')),
    extendOutcomes_zero _ _, extendOutcomes_zero _ _, ?_, ?_, ?_⟩
  · have he (x : Z) : RectangularRounding.loss X (grp ev P' x) (B x) =
        pr St.state Pext (St.bob x) (fun w y => w x ≠ y) := by
      have h := rectLoss_eq_pr St.state (mapOutcome (fun w => w.val x) PL) (St.bob x)
      rw [pr_mapOutcome_left] at h
      change RectangularRounding.loss X (grp ev P' x) (B x) = _ at h
      rw [h]
      exact (pr_mapOutcome_left St.state Subtype.val PL (St.bob x) (fun w y => w x ≠ y)).symm
    rw [← weighted_point hC.pair]
    exact (le_of_eq (sum_congr rfl fun j _ => congrArg (FilterIteration.queryWeight μ j * ·)
      (he j.2).symm)).trans h1
  · have h := rectLoss_eq_pr_transposed St.state PL (pack hQ')
    change RectangularRounding.loss X P' Q' = pr St.state PL QR (fun w w' => w ≠ w') at h
    have hh := pr_mapOutcome St.state Subtype.val Subtype.val PL QR (fun w w' => w ≠ w')
    change pr St.state Pext Qext (fun w w' => w ≠ w') = _ at hh
    have hval : (fun (i j : {w // w ∈ code}) => i.val ≠ j.val) = (fun i j => i ≠ j) := by
      funext i j
      exact propext (Subtype.val_injective.ne_iff)
    rw [hh, hval, ← h]
    exact h2
  · refine (le_of_eq ?_).trans h3
    unfold RectangularRounding.wholeBlockLoss
    refine sum_congr rfl fun T _ => congrArg (μ T * ·) ?_
    change pr St.state (St.alice T) (mapOutcome Subtype.val QR) _ = _
    rw [pr_mapOutcome_right, event_prob]
    have hQR : transposePOVM QR = pack hQ' :=
      POVM.ext fun _ => Matrix.transpose_transpose _
    rw [hQR]
    refine sum_congr rfl fun g _ => sum_congr rfl fun w _ => ?_
    by_cases h : ∃ x ∈ T, g x ≠ w.val x <;> simp [h, f, ev, E, X, pack]

end Papers.LowTotalDegree.ExtendedBlock.Finalization
