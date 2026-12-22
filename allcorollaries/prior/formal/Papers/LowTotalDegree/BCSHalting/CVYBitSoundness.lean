module

public import Papers.LowTotalDegree.BCSHalting.CVYBitFinish
public import Papers.LowTotalDegree.BCSHalting.CVYBitPolynomialDecoder
import Mathlib.Tactic

/-! Assembly of the CVY same-state projective bit-reading decoder from the
exact sampler, the unconditional line decoder, and the two probe transfers. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Matrix Finset Cslib.Quantum
open MixedBlock (prob)
open scoped BigOperators ComplexOrder

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m s b k : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "J" => OuterQuestion F k m
local notation "IA" => AliceQuestion F k m s
local notation "IB" => BobFieldQuestion F k m s

noncomputable def cvyQuantumLoss (ρ : Density) (lambda : F → Bit)
    (A : IA → POVM (Coefficients F s) ι) (B : IB → POVM F κ) (Bob : Fin k → POVM Bit κ) :
    BitTest F k m s → ℝ
  | .inl (a, b, t) => prob ρ (A a) (B b) (fun c y => coefficientEval s t c ≠ y)
  | .inr (a, i) => prob ρ (A a) (Bob i) (fun c y => lambda (coefficientEval s 0 c) ≠ y)

theorem cvyQuantumLoss_nonneg {ρ : Density} (hρ : ρ.PosSemidef) (lambda : F → Bit)
    (A : IA → POVM (Coefficients F s) ι) (B : IB → POVM F κ) (Bob : Fin k → POVM Bit κ)
    (test : BitTest F k m s) : 0 ≤ cvyQuantumLoss ρ lambda A B Bob test := by
  rcases test with ⟨a, b, t⟩ | ⟨a, i⟩
  · exact RecoveryDistance.prob_nonneg hρ _ _ _
  · exact RecoveryDistance.prob_nonneg hρ _ _ _

private theorem cvyExpect_product {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 xy : X × Y, f xy) = 𝔼 x : X, 𝔼 y : Y, f (x, y) := by
  rw [← Finset.univ_product_univ, expect_product]

/-- Same-state projective bit recovery against arbitrary finite-dimensional
original POVMs, for the checked CVY sampler. The scalar constant K is the
one from the already-proved absolute line theorem. -/
theorem cvyBitSoundness {ρ : Density} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hk : 0 < k) (hm : 0 < m) (hs : 0 < s)
    (hb : s * 2 ^ (s - 1) ≤ b) (hqs : 3200 * (s + 1) ≤ Fintype.card F)
    (hqb : 3200 * (b + 1) ≤ Fintype.card F)
    (locations : Fin k → Point F m) (lambda : F → Bit)
    (A : IA → POVM (Coefficients F s) ι) (B : IB → POVM F κ) (Bob : Fin k → POVM Bit κ) :
    ∃ M : POVM (Fin k → Bit) ι, EndToEnd.IsProjPOVM M ∧
      (𝔼 i : Fin k, prob ρ M (Bob i) (fun a y => a i ≠ y)) ≤
        (21 + 39 * RevisedTensor.revisedConstant 100) *
          cvyProbeConstant (RevisedTensor.revisedConstant 100) *
          bitRealExpect (bitTestLaw locations hk hm hs) (cvyQuantumLoss ρ lambda A B Bob) := by
  let f (draw : BitDraw F k m s) := cvyQuantumLoss ρ lambda A B Bob (testForDraw locations draw)
  let e := bitRealExpect (bitDrawLaw hk hm hs) f
  let K := RevisedTensor.revisedConstant 100
  have hK : 0 ≤ K := by dsimp [K, RevisedTensor.revisedConstant]; positivity
  have hq₁ : 2 * s + 1 ≤ Fintype.card F := by omega
  have hq₂ : 2 * b + 1 ≤ Fintype.card F := by omega
  have heq : bitRealExpect (bitTestLaw locations hk hm hs) (cvyQuantumLoss ρ lambda A B Bob) =
      e := by rw [bitTestLaw, bitRealExpect_map]; rfl
  rw [heq]
  obtain ⟨hiO, hiP, hhO, hdO, hhP, hdP, hhZ, hdZ⟩ :=
    cvyBranchCosts_le f (fun draw => cvyQuantumLoss_nonneg hρ lambda A B Bob
      (testForDraw locations draw)) hk hm hs
  let localA (j : J) (l : LocalVerifierSampler.Line F s) := A (.inl (j, l))
  let localB (j : J) (y : Point F s) := B (.inl (j, y))
  let probe (j : J) (t : F) (z : Point F s) := A (.inr (j, t, z))
  let p (_l : LocalVerifierSampler.Line F s) (c : Coefficients F s) :=
    polynomialOfCoefficients s c
  have hlocal (j : J) : bitParamLineLoss ρ (localA j) p (localB j) = cvyInnerAverage f j := by
    simp only [bitParamLineLoss, p, eval_polynomialOfCoefficients, cvyInnerAverage, f,
      testForDraw, cvyQuantumLoss, localA, localB]
  choose P Q hP hQ hPs hQs hPred hGlob hWhole using
    fun j => cvyLineDecoder hρ htr hs hqs (localA j) p (localB j)
      (fun _ c => polynomialOfCoefficients_degree c)
  have hPr (j : J) :
      (𝔼 y : Point F s, prob ρ (P j) (localB j y) (fun w c => w y ≠ c)) ≤
        K * cvyInnerAverage f j := by
    rw [Fintype.expect_eq_sum_div_card, sum_div, ← hlocal]
    exact hPred j
  have hGl (j : J) : prob ρ (P j) (Q j) (· ≠ ·) ≤ K * cvyInnerAverage f j := by
    rw [← hlocal]
    exact hGlob j
  have hPromote {T R : Type} [Fintype T] [Fintype R] (j : T → J) (t : T → F)
      (read : F → R) (N : T → POVM R κ)
      (hi : (𝔼 a : T, cvyInnerAverage f (j a)) ≤ 4 * e)
      (hh : (𝔼 a : T, 𝔼 z : Point F s, 𝔼 u : NonzeroParameter F,
        prob ρ (probe (j a) (t a) z) (localB (j a) (probePoint (t a) z u.val))
          (fun c y => coefficientEval s u.val c ≠ y)) ≤ 16 * e)
      (hd : (𝔼 a : T, 𝔼 z : Point F s, prob ρ (probe (j a) (t a) z) (N a)
        (fun c y => read (coefficientEval s 0 c) ≠ y)) ≤ 16 * e) :
      (𝔼 a : T, prob ρ (P (j a)) (N a) (fun w y => read (w (momentPoint s (t a))) ≠ y)) ≤
        cvyProbeConstant K * e := by
    refine cvyBranch_promote hρ hq₁ j t read probe localB P Q N hQs hh hd ?_ ?_
    · calc
        _ ≤ 𝔼 a : T, K * cvyInnerAverage f (j a) := expect_le_expect fun a _ => hPr (j a)
        _ = K * (𝔼 a : T, cvyInnerAverage f (j a)) := (mul_expect _ _ _).symm
        _ ≤ 4 * K * e := by linarith [mul_le_mul_of_nonneg_left hi hK]
    · calc
        _ ≤ 𝔼 a : T, K * cvyInnerAverage f (j a) := expect_le_expect fun a _ => hGl (j a)
        _ = K * (𝔼 a : T, cvyInnerAverage f (j a)) := (mul_expect _ _ _).symm
        _ ≤ 4 * K * e := by linarith [mul_le_mul_of_nonneg_left hi hK]
  let outerB (y : Point F m) := B (.inr y)
  let L (i : Fin k) (v : Point F m) := P (.inr (i, v))
  have ho : (𝔼 l : LocalVerifierSampler.Line F m, 𝔼 t : F,
      prob ρ (P (.inl l)) (outerB (LocalVerifierSampler.point l t))
        (fun a c => a (momentPoint s t) ≠ c)) ≤ cvyProbeConstant K * e := by
    have hl := hPromote (T := LocalVerifierSampler.Line F m × F) (fun a => .inl a.1)
      Prod.snd id (fun a => outerB (LocalVerifierSampler.point a.1 a.2))
    simp only [cvyExpect_product, Fintype.expect_const] at hl
    apply hl
    · exact hiO
    · exact hhO
    · exact hdO
  have haway : (𝔼 i : Fin k, 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F,
      prob ρ (L i v) (outerB (locations i + t.val • v)) (fun a c => a (momentPoint s t.val) ≠ c)) ≤
        cvyProbeConstant K * e := by
    have hl := hPromote (T := Fin k × Point F m × NonzeroParameter F)
      (fun a => .inr (a.1, a.2.1)) (fun a => a.2.2.val) id
      (fun a => outerB (locations a.1 + a.2.2.val • a.2.1))
    simp only [cvyExpect_product, Fintype.expect_const] at hl
    apply hl
    · exact hiP
    · exact hhP
    · have ht (u : NonzeroParameter F) : (u.val = 0) = False :=
        propext (iff_false_intro u.property)
      simpa only [cvyBranchCosts, cvyDirectAverage, f, testForDraw, ht, ite_false,
        cvyQuantumLoss, outerPoint, outerBase, outerStep, outerB, probe, id_eq, e] using hdP
  have hzero : (𝔼 i : Fin k, 𝔼 v : Point F m, prob ρ (L i v) (Bob i)
      (fun a c => lambda (a (momentPoint s 0)) ≠ c)) ≤ cvyProbeConstant K * e := by
    have hl := hPromote (T := Fin k × Point F m) (fun a => .inr a) (fun _ => 0)
      lambda (fun a => Bob a.1)
    simp only [cvyExpect_product] at hl
    apply hl
    · exact hiP
    · exact hhZ
    · simpa only [cvyBranchCosts, cvyDirectAverage, f, testForDraw, ite_true,
        cvyQuantumLoss, probe, e] using hdZ
  let outerA (l : LocalVerifierSampler.Line F m) := P (.inl l)
  let outerPoly (_l : LocalVerifierSampler.Line F m) (w : Point F s → F) := innerPullback w
  have houterLoss : bitParamLineLoss ρ outerA outerPoly outerB ≤ cvyProbeConstant K * e := by
    refine le_trans ?_ ho
    apply expect_le_expect
    intro l _
    apply expect_le_expect
    intro t _
    apply le_of_eq
    apply cvy_prob_congr_supported
    intro a c ha _
    have hmem : a ∈ EndToEnd.code F s s := by
      by_contra hn
      exact ha (hPs (.inl l) _ hn)
    change (innerPullback a).eval t ≠ c ↔ _
    rw [innerPullback_eval t hmem]
  obtain ⟨P', Q', hP', hQ', hPs', hQs', hPred', hGlob', hWhole'⟩ :=
    cvyLineDecoder hρ htr hm hqb outerA outerPoly outerB (fun _ w => innerPullback_degree w hb)
  refine cvyFinish hρ hq₂ hb hk locations P' Q' hP' hQs' L
    (fun i v => hPs (.inr (i, v))) outerB Bob lambda haway ?_ ?_ hzero
  · rw [Fintype.expect_eq_sum_div_card, sum_div]
    simpa only [mul_assoc] using hPred'.trans (mul_le_mul_of_nonneg_left houterLoss hK)
  · simpa only [mul_assoc] using hGlob'.trans (mul_le_mul_of_nonneg_left houterLoss hK)

end Papers.LowTotalDegree.BCSHalting.CVY
