module

public import Papers.LowTotalDegree.PredictorTransport
public import Papers.LowTotalDegree.BoostFromEstimate
public import Papers.LowTotalDegree.BlockFirstEstimate
import Mathlib.Tactic

/-! The block theorem and its affine-line specialization, on the original strategy. -/

@[expose] public section

namespace Papers.LowTotalDegree.EndToEnd

open Matrix Finset Cslib.PCP Cslib.Quantum Comparison StrategyMatrix ResidualBoost
open _root_.Papers.LowTotalDegree.Filter FilterIteration TracialSignDecoding
open scoped ComplexOrder

section Estimate

variable {X Sig ι κ : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {C : Finset (X → Sig)} {μ : Finset X → ℝ} {χ R δ : ℝ}
  {St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ}

omit [Fintype X] [DecidableEq X] [Fintype Sig] in
private lemma wordDist_eq_card (s : Finset X) (a b : X → Sig) :
    wordDist s a b = ((s.filter fun x => a x ≠ b x).card : ℝ) / (s.card : ℝ) := by
  unfold wordDist mismatch
  have he (x : X) : (if a x = b x then (0 : ℝ) else 1) =
      if a x ≠ b x then 1 else 0 := by by_cases h : a x = b x <;> simp [h]
  simp only [he, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

private theorem PreparedBlock.firstEstimate (P : PreparedBlock C μ St δ) (h : BlockHyp C μ χ R) :
    InitialEstimate μ (fun j => grp (fun (g : X → Sig) x => g x)
      (P.alice j.1).effect j.2) (fun (p : {p // p ∈ C}) x => p.1 x) R := by
  classical
  obtain ⟨g₀, hg₀⟩ := h.nonempty
  have hX : Nonempty X := Fintype.card_pos_iff.mp (by have := h.pair.two_le_card; omega)
  let _ := hX
  let _ : Nonempty Sig := ⟨g₀ (Classical.arbitrary X)⟩
  let _ : Nonempty (X → Sig) := ⟨g₀⟩
  let tag (s : Finset X) (g : X → Sig) : X → Sig :=
    if μ s ≠ 0 ∧ ¬ Legal C s g then g₀ else g
  have tag_legal (s) (hs : μ s ≠ 0) (g) : Legal C s (tag s g) := by
    by_cases hg : Legal C s g
    · simp [tag, hg]
    · simpa [tag, hs, hg] using legal_word (⟨g₀, hg₀⟩ : {p // p ∈ C}) s
  have hag (s) (hs : μ s ≠ 0) (g g' : X → Sig)
      (hd : ∃ x ∈ s, tag s g x ≠ tag s g' x) :=
    h.agree s hs _ _ (tag_legal s hs g) (tag_legal s hs g') hd
  have hClass (g : Finset X → X → Sig) (a : X → Sig) :
      ∃ p : {p // p ∈ C}, wordDist univ p.1 a ≤ R * ∑ s, μ s * wordDist s a (tag s (g s)) := by
    obtain ⟨p, hp, hr⟩ := h.classical (fun s => tag s (g s)) (fun s hs => tag_legal s hs _) a
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [wordDist_eq_card, card_univ]
    refine hr.trans_eq ?_
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [wordDist_eq_card]
    rw [show s.filter (fun x => a x ≠ tag s (g s) x) =
      s.filter (fun x => tag s (g s) x ≠ a x) from
        Finset.filter_congr fun _ _ => not_congr eq_comm]
  have hgrp (j : Finset X × X) :
      Merge.group (fun j g => tag j.1 g j.2) (P.alice j.1).effect j =
        grp (fun (g : X → Sig) x => g x) (P.alice j.1).effect j.2 := by
    funext a
    simp only [Merge.group, grp, sum_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases ht : μ j.1 ≠ 0 ∧ ¬ Legal C j.1 g
    · rw [P.alice_legal _ ht.1 _ ht.2]
      simp
    · simp [tag, ht]
  intro V B hV hV1 hB
  obtain ⟨F, hF, he⟩ := GeneralFirstEstimate.block_first_estimate h.pair
    (fun s => (P.alice s).effect) (fun s => ⟨(P.alice s).posSemidef, (P.alice s).sum_effect⟩)
    tag (fun (p : {p // p ∈ C}) => p.1) ⟨g₀, hg₀⟩ h.chi_nonneg h.chi_le
    (by linarith [h.one_le_R]) hag hClass V B hV hV1 hB
  exact ⟨F, hF, by simpa only [hgrp] using he⟩

/-- Proposition 4.2 for a cslib strategy: Bob's word POVM lives on his original
space and its error refers to the original state and Alice measurements. -/
theorem block_first_estimate_strategy (h : BlockHyp C μ χ R)
    (game : TwoProverGame (Finset X) X (X → Sig) Sig) (hGame : IsBlockGame μ game)
    (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ) (hSt : LegalStrategy C μ St) :
    ∃ Q : POVM {p // p ∈ C} κ,
      (∑ j : Finset X × X, queryWeight μ j *
        pr St.state (St.alice j.1) Q (fun g p => g j.2 ≠ p.1 j.2)) ≤
      initialConstant R * (1 - game.quantumWinProb St) ^ (1 / 16 : ℝ) := by
  classical
  obtain ⟨P⟩ := exists_preparedBlock h game hGame St hSt
  have htr : (P.V * P.V).trace.re = 1 := by rw [P.tr, Complex.one_re]
  let B := fun x => (P.bob x).effect
  let M := fun (j : Finset X × X) => grp (fun (g : X → Sig) x => g x) (P.alice j.1).effect j.2
  have hB (x) : IsProjMeas (B x) :=
    ⟨fun a => ⟨((P.bob x).posSemidef a).isHermitian.eq, P.bob_proj x a⟩, (P.bob x).sum_effect⟩
  have hM (j) : IsProjMeas (M j) := projective_grouped (P.alice j.1) (P.alice_proj j.1) j.2
  have hl : (∑ j : Finset X × X, queryWeight μ j * dsq P.V (M j) (B j.2)) =
      1 - game.quantumWinProb St := by
    have hh := P.hs_eq
    rw [dAB_eq_double_loss (queryWeight μ) Prod.snd hM hB P.pos.isHermitian] at hh
    linarith
  obtain ⟨F, hF, he⟩ := P.firstEstimate h P.V B P.pos htr
    (fun x => projMeas_isPOVM (hB x))
  let Q : POVM {p // p ∈ C} (AnalysisIndex X Sig ι κ) := ⟨F, hF.1, hF.2⟩
  refine ⟨transposePOVM (compressPOVM P.right P.right_iso Q), ?_⟩
  rw [← P.predictor_loss (fun p x => p.1 x) Q]
  change _ ≤ initialConstant R *
    (∑ j : Finset X × X, queryWeight μ j * dsq P.V (M j) (B j.2)) ^ (1 / 16 : ℝ) at he
  rw [hl] at he
  exact he

/-- The completed Section 5 predictor, expressed on Bob's original local space. -/
theorem block_predictor (h : BlockHyp C μ χ R)
    (game : TwoProverGame (Finset X) X (X → Sig) Sig) (hGame : IsBlockGame μ game)
    (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ) (hSt : LegalStrategy C μ St) :
    ∃ Q : POVM {p // p ∈ C} κ,
      (∑ j : Finset X × X, queryWeight μ j *
        pr St.state (St.alice j.1) Q (fun g p => g j.2 ≠ p.1 j.2)) ≤
        boostConstant R * (1 - game.quantumWinProb St) := by
  classical
  obtain ⟨P⟩ := exists_preparedBlock h game hGame St hSt
  let E := fun s => (P.alice s).effect
  let B := fun x => (P.bob x).effect
  let loc (g : X → Sig) (x : X) := g x
  let ev (p : {p // p ∈ C}) (x : X) := p.1 x
  let _ : Nonempty {p // p ∈ C} := ⟨⟨h.nonempty.choose, h.nonempty.choose_spec⟩⟩
  have hE (s) : IsProjMeas (E s) :=
    ⟨fun g => ⟨((P.alice s).posSemidef g).isHermitian.eq, P.alice_proj s g⟩, (P.alice s).sum_effect⟩
  have hB (x) : IsProjMeas (B x) :=
    ⟨fun a => ⟨((P.bob x).posSemidef a).isHermitian.eq, P.bob_proj x a⟩, (P.bob x).sum_effect⟩
  obtain ⟨F, hF, he⟩ := boost_from_initialEstimate h.pair E hE
    (fun s => Round.orth_of_sum_one (hE s).1 (hE s).2) loc ev h.chi_nonneg h.chi_le
    (fun s g p x hs hg hx hd =>
      legal_answer_agreement h p hs (not_not.mp fun hl => hg (P.alice_legal s hs g hl))
        ⟨x, hx, hd⟩) hB P.pos P.hs_eq h.one_le_R (P.firstEstimate h)
  let Q : POVM {p // p ∈ C} (AnalysisIndex X Sig ι κ) := ⟨F, hF.1, hF.2⟩
  refine ⟨transposePOVM (compressPOVM P.right P.right_iso Q), ?_⟩
  rw [← P.predictor_loss ev Q]
  exact he

end Estimate

/-- Theorem 2.1 of tensor-stability, with explicit constant depending only on the classical
decoding constant. Both projective predictors act on the original spaces. -/
theorem block : BlockTheorem blockConstant := by
  intro X Sig _ _ _ _ C μ χ R h game hGame ι κ _ _ _ _ St hSt
  obtain ⟨Q, hQ⟩ := block_predictor h game hGame St hSt
  exact BlockFinalization.threeBounds_of_predictor h hGame St hSt Q hQ

/-- The affine-line theorem, under precisely the paper's classical decoding input. -/
theorem line_soundness : LineTheorem blockConstant := line_of_block block

/-- The explicit Friedl–Sudan input yields the absolute line constant. -/
theorem line_soundness_FS (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ)
    (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F) (hFS : FriedlSudan (code F m d) lineLaw)
    (G : TwoProverGame (Finset (Fin m → F)) (Fin m → F) ((Fin m → F) → F) F)
    (hG : IsBlockGame lineLaw G) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (St : QuantumStrategy (Finset (Fin m → F)) (Fin m → F) ((Fin m → F) → F) F ι κ)
    (hSt : LegalStrategy (code F m d) lineLaw St) :
    ThreeBounds (code F m d) lineLaw St (blockConstant 100) (1 - G.quantumWinProb St) :=
  line_of_block_FS block F m d hm hq hFS G hG ι κ St hSt

end Papers.LowTotalDegree.EndToEnd
