module

public import Papers.LowTotalDegree.BCSHalting.ContinuousEvents
public import Papers.LowTotalDegree.BCSHalting.SharpBlock
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset Set Cslib.Quantum
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {N M X Sig : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
  [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]

local notation "Density" => Matrix (N × M) (N × M) ℂ
local notation "LeftFamily" => Finset X → (X → Sig) → Matrix N N ℂ
local notation "RightFamily" => X → Sig → Matrix M M ℂ
local notation "Action" => DecoderPair N M (X → Sig)

def supportedProjectors (N : Type*) [Fintype N] [DecidableEq N]
    (code : Finset (X → Sig)) : Set ((X → Sig) → Matrix N N ℂ) :=
  {P | Filter.IsProjMeas P ∧ ∀ w ∉ code, P w = 0}

omit [DecidableEq Sig] in
theorem supportedProjectors_compact (code : Finset (X → Sig)) :
    IsCompact (supportedProjectors N code) := by
  have h :
      supportedProjectors N code =
        {P : (X → Sig) → Matrix N N ℂ | Filter.IsProjMeas P} ∩
        ⋂ (w : X → Sig), ⋂ (_ : w ∉ code), {P | P w = 0} := by
    ext P
    simp [supportedProjectors]
  rw [h]
  exact projective_set_compact.inter_right
    (isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply w) continuous_const)

omit [DecidableEq Sig] in
theorem supportedProjectors_nonempty {code : Finset (X → Sig)} (hc : code.Nonempty) :
    (supportedProjectors N code).Nonempty := by
  classical
  obtain ⟨w, hw⟩ := hc
  let P (g : X → Sig) : Matrix N N ℂ := if g = w then 1 else 0
  refine ⟨P, ⟨?_, by simp [P]⟩, ?_⟩
  · intro g
    by_cases hg : g = w <;> simp [P, hg]
  · intro g hg
    have hn : g ≠ w := fun he => hg (he.symm ▸ hw)
    simp [P, hn]

local instance {I J : Type*} [Finite I] [Finite J] :
    BorelSpace (Matrix I J ℂ) := inferInstanceAs (BorelSpace (I → J → ℂ))

local instance {I J : Type*} [Finite I] [Finite J] :
    SecondCountableTopology (Matrix I J ℂ) :=
  inferInstanceAs (SecondCountableTopology (I → J → ℂ))

set_option maxHeartbeats 750000 in
-- Matrix-valued strategy families and decoder coordinates share the finite Borel products.
theorem sharp_block_measurable {Seed : Type*} [MeasurableSpace Seed]
    {code : Finset (X → Sig)} {allowed : Finset X → (X → Sig) → Prop}
    {μ : Finset X → ℝ} {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (ρ : Seed → Density) (hρ : ∀ t, (ρ t).PosSemidef) (hρ₁ : ∀ t, (ρ t).trace = 1)
    (A : Seed → Finset X → POVM (X → Sig) N) (B : Seed → X → POVM Sig M)
    (hA : Measurable (fun t b => (A t b).effect)) (hB : Measurable (fun t x => (B t x).effect))
    (hρm : Measurable ρ)
    (hLegal : ∀ t b, μ b ≠ 0 → ∀ g, ¬allowed b g → (A t b).effect g = 0) :
    ∃ P : Seed → Action, Measurable P ∧ ∀ t,
      (P t).1 ∈ supportedProjectors N code ∧ (P t).2 ∈ supportedProjectors M code ∧
      rawDecodeLeft (ρ t) (P t).1 (fun x => (B t x).effect) ≤
        sharpBlockConstant R * MixedBlock.loss (ρ t) μ (A t) (B t) ∧
      rawDecodeAgree (ρ t) (P t).1 (P t).2 ≤
        sharpBlockConstant R * MixedBlock.loss (ρ t) μ (A t) (B t) ∧
      rawDecodeWhole (ρ t) μ (fun b => (A t b).effect) (P t).2 ≤
        sharpBlockConstant R * MixedBlock.loss (ρ t) μ (A t) (B t) := by
  let K : Set Action := supportedProjectors N code ×ˢ supportedProjectors M code
  let D := Density × (LeftFamily × RightFamily)
  let a (t : Seed) : LeftFamily := fun b => (A t b).effect
  let b (t : Seed) : RightFamily := fun x => (B t x).effect
  let data (t : Seed) : D := (ρ t, a t, b t)
  let loss (d : D) := rawBlockLoss d.1 μ d.2.1 d.2.2
  let err (t : Seed) := sharpBlockConstant R * loss (data t)
  let L (v : D × Action) := rawDecodeLeft v.1.1 v.2.1 v.1.2.2
  let C (v : D × Action) := rawDecodeAgree v.1.1 v.2.1 v.2.2
  let W (v : D × Action) := rawDecodeWhole v.1.1 μ v.1.2.1 v.2.2
  have he : Measurable err := measurable_const.mul
    (Finset.measurable_sum _ fun j _ => measurable_const.mul
      (measurable_rawBorn hρm (hA.eval (a := j.1)) (hB.eval (a := j.2)) _))
  have hL : Continuous L :=
    continuous_rawDecodeLeft continuous_fst.fst continuous_snd.fst continuous_fst.snd.snd
  have hC : Continuous C :=
    continuous_rawDecodeAgree continuous_fst.fst continuous_snd.fst continuous_snd.snd
  have hW : Continuous W :=
    continuous_rawDecodeWhole μ continuous_fst.fst continuous_fst.snd.fst continuous_snd.snd
  let map (v : Seed × Action) : D × Action := (data v.1, v.2)
  let L' (v : Seed × Action) := L (map v) - err v.1
  let C' (v : Seed × Action) := C (map v) - err v.1
  let W' (v : Seed × Action) := W (map v) - err v.1
  have hρ' : Measurable (fun v : Seed × Action => ρ v.1) := hρm.comp measurable_fst
  have hA' : Measurable (fun v : Seed × Action => a v.1) := hA.comp measurable_fst
  have hB' : Measurable (fun v : Seed × Action => b v.1) := hB.comp measurable_fst
  have hL' : Measurable L' := (Finset.measurable_sum _ fun x _ =>
    (measurable_rawBorn hρ' measurable_snd.fst (hB'.eval (a := x)) _).div_const _).sub
      (he.comp measurable_fst)
  have hC' : Measurable C' :=
    (measurable_rawBorn hρ' measurable_snd.fst measurable_snd.snd (· ≠ ·)).sub
      (he.comp measurable_fst)
  have hW' : Measurable W' := (Finset.measurable_sum _ fun b _ => measurable_const.mul
    (measurable_rawBorn hρ' (hA'.eval (a := b)) measurable_snd.snd _)).sub
      (he.comp measurable_fst)
  have hs (t : Seed) : Continuous (fun v : Action => map (t, v)) := by
    change Continuous (fun v : Action => (data t, v))
    exact continuous_const.prodMk continuous_id
  have hp (t : Seed) : ∃ v ∈ K, L' (t, v) ≤ 0 ∧ C' (t, v) ≤ 0 ∧ W' (t, v) ≤ 0 := by
    obtain ⟨P, Q, hP, hQ, hp, hq, h₁, h₂, h₃⟩ :=
      sharp_block (hρ t) (hρ₁ t) h (A t) (B t) (hLegal t)
    have hp' : Filter.IsProjMeas P.effect :=
      ⟨fun w => ⟨(P.posSemidef w).isHermitian.eq, hP w⟩, P.sum_effect⟩
    have hq' : Filter.IsProjMeas Q.effect :=
      ⟨fun w => ⟨(Q.posSemidef w).isHermitian.eq, hQ w⟩, Q.sum_effect⟩
    exact ⟨(P.effect, Q.effect), ⟨⟨hp', hp⟩, ⟨hq', hq⟩⟩,
      sub_nonpos.mpr h₁, sub_nonpos.mpr h₂, sub_nonpos.mpr h₃⟩
  obtain ⟨P, hP, hh⟩ := measurable_three_bounds K
    ((supportedProjectors_compact code).prod (supportedProjectors_compact code))
    ((supportedProjectors_nonempty h.nonempty).prod (supportedProjectors_nonempty h.nonempty))
    L' C' W' hL' hC' hW'
    (fun t => ((hL.comp (hs t)).sub (continuous_const (y := err t))).continuousOn)
    (fun t => ((hC.comp (hs t)).sub (continuous_const (y := err t))).continuousOn)
    (fun t => ((hW.comp (hs t)).sub (continuous_const (y := err t))).continuousOn) hp
  exact ⟨P, hP, fun t => ⟨(hh t).1.1, (hh t).1.2, sub_nonpos.mp (hh t).2.1,
    sub_nonpos.mp (hh t).2.2.1, sub_nonpos.mp (hh t).2.2.2⟩⟩

open MeasureTheory FilterIteration

private theorem weighted_in_unit {I : Type*} [Fintype I] (w f : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∑ i, w i * f i ∧ (∑ i, w i * f i) ≤ 1 := by
  exact ⟨sum_nonneg fun i _ => mul_nonneg (hw i) (hf i).1,
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (hw i)).trans_eq (by simp [hs])⟩

private theorem integral_le_constant_mul {Seed : Type*} [MeasurableSpace Seed]
    (ν : Measure Seed) [IsFiniteMeasure ν] {f g : Seed → ℝ}
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (bg : ∀ s, 0 ≤ g s ∧ g s ≤ 1) (K : ℝ) (h : ∀ s, f s ≤ K * g s) :
    (∫ s, f s ∂ν) ≤ K * ∫ s, g s ∂ν := by
  have hi (F : Seed → ℝ) (hm : Measurable F) (hb : ∀ s, 0 ≤ F s ∧ F s ≤ 1) :
      Integrable F ν := ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded
        (ae_of_all ν fun s => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb s).1] using (hb s).2)⟩
  exact (integral_mono (hi _ hf bf) ((hi _ hg bg).const_mul K) h).trans_eq
    (integral_const_mul K g)

set_option maxHeartbeats 850000 in
-- The selector returns a single measurable pair for all three original-state experiments.
theorem sharp_block_integrated {Seed : Type*} [MeasurableSpace Seed]
    (ν : Measure Seed) [IsProbabilityMeasure ν]
    {code : Finset (X → Sig)} {allowed : Finset X → (X → Sig) → Prop}
    {μ : Finset X → ℝ} {χ R : ℝ} (h : ExtendedBlock.Hyp code allowed μ χ R)
    (ρ : Seed → Density) (hρ : ∀ t, (ρ t).PosSemidef) (hρ₁ : ∀ t, (ρ t).trace = 1)
    (A : Seed → Finset X → POVM (X → Sig) N) (B : Seed → X → POVM Sig M)
    (hA : Measurable (fun t b => (A t b).effect)) (hB : Measurable (fun t x => (B t x).effect))
    (hρm : Measurable ρ)
    (hLegal : ∀ t b, μ b ≠ 0 → ∀ g, ¬allowed b g → (A t b).effect g = 0) :
    ∃ P : Seed → Action, Measurable P ∧
      (∀ t, (P t).1 ∈ supportedProjectors N code ∧ (P t).2 ∈ supportedProjectors M code) ∧
      let δ := ∫ t, MixedBlock.loss (ρ t) μ (A t) (B t) ∂ν
      (∫ t, rawDecodeLeft (ρ t) (P t).1 (fun x => (B t x).effect) ∂ν) ≤
        sharpBlockConstant R * δ ∧
      (∫ t, rawDecodeAgree (ρ t) (P t).1 (P t).2 ∂ν) ≤ sharpBlockConstant R * δ ∧
      (∫ t, rawDecodeWhole (ρ t) μ (fun b => (A t b).effect) (P t).2 ∂ν) ≤
        sharpBlockConstant R * δ := by
  obtain ⟨P, hP, H⟩ := sharp_block_measurable h ρ hρ hρ₁ A B hA hB hρm hLegal
  refine ⟨P, hP, fun t => ⟨(H t).1, (H t).2.1⟩, ?_⟩
  dsimp only
  let E (t : Seed) : LeftFamily := fun b => (A t b).effect
  let F (t : Seed) : RightFamily := fun x => (B t x).effect
  let δ (t : Seed) := rawBlockLoss (ρ t) μ (E t) (F t)
  have hA' (t b) : Comparison.IsPOVM (E t b) :=
    ⟨(A t b).posSemidef, (A t b).sum_effect⟩
  have hB' (t x) : Comparison.IsPOVM (F t x) :=
    ⟨(B t x).posSemidef, (B t x).sum_effect⟩
  have hPL (t) : Comparison.IsPOVM (P t).1 :=
    ResidualBoost.projMeas_isPOVM (H t).1.1
  have hQR (t) : Comparison.IsPOVM (P t).2 :=
    ResidualBoost.projMeas_isPOVM (H t).2.1.1
  have hd (t) : 0 ≤ δ t ∧ δ t ≤ 1 :=
    weighted_in_unit _ _ (query_nonneg h.pair) (query_sum h.pair) fun j =>
      rawBorn_bounds (hρ t) (hρ₁ t) (hA' t j.1) (hB' t j.2) _
  have hL (t) : 0 ≤ rawDecodeLeft (ρ t) (P t).1 (F t) ∧
      rawDecodeLeft (ρ t) (P t).1 (F t) ≤ 1 := by
    have hn : 0 < (Fintype.card X : ℝ) := by
      have hh := h.pair.two_le_card
      exact_mod_cast (show 0 < Fintype.card X by omega)
    unfold rawDecodeLeft
    simp only [div_eq_mul_inv, mul_comm]
    exact weighted_in_unit _ _ (fun _ => inv_nonneg.mpr hn.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, hn.ne']) fun x =>
        rawBorn_bounds (hρ t) (hρ₁ t) (hPL t) (hB' t x) _
  have hC (t) : 0 ≤ rawDecodeAgree (ρ t) (P t).1 (P t).2 ∧
      rawDecodeAgree (ρ t) (P t).1 (P t).2 ≤ 1 :=
    rawBorn_bounds (hρ t) (hρ₁ t) (hPL t) (hQR t) _
  have hW (t) : 0 ≤ rawDecodeWhole (ρ t) μ (E t) (P t).2 ∧
      rawDecodeWhole (ρ t) μ (E t) (P t).2 ≤ 1 :=
    weighted_in_unit _ _ h.pair.nonneg h.pair.sum_eq_one fun b =>
      rawBorn_bounds (hρ t) (hρ₁ t) (hA' t b) (hQR t) _
  have hdm : Measurable δ := Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_rawBorn hρm (hA.eval (a := j.1)) (hB.eval (a := j.2)) _)
  have hLm : Measurable (fun t => rawDecodeLeft (ρ t) (P t).1 (F t)) :=
    Finset.measurable_sum _ fun x _ =>
      (measurable_rawBorn hρm hP.fst (hB.eval (a := x)) _).div_const _
  have hCm := measurable_rawBorn hρm hP.fst hP.snd (· ≠ ·)
  have hWm : Measurable (fun t => rawDecodeWhole (ρ t) μ (E t) (P t).2) :=
    Finset.measurable_sum _ fun b _ =>
      measurable_const.mul (measurable_rawBorn hρm (hA.eval (a := b)) hP.snd _)
  exact ⟨integral_le_constant_mul ν hLm hdm hL hd _ (fun t => (H t).2.2.1),
    integral_le_constant_mul ν hCm hdm hC hd _ (fun t => (H t).2.2.2.1),
    integral_le_constant_mul ν hWm hdm hW hd _ (fun t => (H t).2.2.2.2)⟩

end Papers.LowTotalDegree.BCSHalting
