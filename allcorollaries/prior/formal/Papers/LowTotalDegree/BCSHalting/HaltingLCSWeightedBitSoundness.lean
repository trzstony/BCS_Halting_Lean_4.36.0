module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitFinish
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSTracialLine
import Mathlib.Tactic

/-! Halting-LCS weighted bit-reading soundness. All measurements remain on
the original maximally entangled state and original spaces. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVY.Weighted

open Matrix Finset Cslib.Quantum StrategyMatrix
open CVYBase (maxDensity maxDensity_psd)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder

def lineConstant : ℝ :=
  6 * sharpBlockConstant HaltingLCSTracialLine.exceptionalIncidences

theorem lineConstant_nonneg : 0 ≤ lineConstant := by
  unfold lineConstant sharpBlockConstant
  positivity

def soundnessConstant : ℝ :=
  (21 + 39 * lineConstant) * cvyProbeConstant lineConstant

private theorem half_of_quadratic {n d q : ℕ}
    (h : 3200 * (d + 1) ≤ q ∨ 8 * (n + 1) * (d + 1) ^ 2 ≤ q) : 2 * d + 1 ≤ q := by
  rcases h with h | h
  · omega
  · calc
      2 * d + 1 ≤ 8 * (d + 1) := by omega
      _ = (8 * (d + 1)) * (1 * 1) := by simp
      _ ≤ (8 * (d + 1)) * ((n + 1) * (d + 1)) := by gcongr <;> omega
      _ = 8 * (n + 1) * (d + 1) ^ 2 := by ring
      _ ≤ _ := h

variable {F D U : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype U] {m s b k : ℕ}

local notation "ρ" => (maxDensity D)
local notation "J" => OuterQuestion F k m
local notation "IA" => AliceQuestion F k m s
local notation "IB" => BobFieldQuestion F k m s

/-- Feed the checked tracial same-transpose decoder into the older
three-budget proof interface, using the quadratic field-size alternative
as well as the linear one. -/
theorem tracialLineDecoder (hm : 0 < m)
    (hq : 3200 * (b + 1) ≤ Fintype.card F ∨
      8 * (m + 1) * (b + 1) ^ 2 ≤ Fintype.card F)
    (A : LocalVerifierSampler.Line F m → POVM U D)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F) (B : Point F m → POVM F D)
    (hp : ∀ l u, (p l u).natDegree ≤ b) :
    MixedBlock.ThreeBounds ρ (EndToEnd.code F m b) EndToEnd.lineLaw (bitLinePOVM hm A p) B
      lineConstant (bitParamLineLoss ρ A p B) := by
  have h := HaltingLCSTracialLine.either hm hq (bitLinePOVM hm A p) B
    (bitLinePOVM_legal hm A p hp)
  rw [bitParamLineLoss_eq maxDensity_psd hm A p B] at h
  obtain ⟨Q, hQ, hQs, hP, hPs, hZero, hPoint, _, hWhole⟩ := h
  refine ⟨transposePOVM Q, Q, hP, hQ, hPs, hQs, hPoint, ?_, hWhole⟩
  rw [hZero]
  exact mul_nonneg lineConstant_nonneg
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      RecoveryDistance.prob_nonneg maxDensity_psd _ _ _)

/-- Soundness for the actual ξ-weighted bit game. There is a single
projective measurement on Alice's input space, with error averaged
against the prescribed law and exact agreement with its physical transpose. -/
theorem soundness (ξ : PMF (Fin k)) (hm : 0 < m) (hs : 0 < s)
    (hb : s * 2 ^ (s - 1) ≤ b)
    (hqs : 3200 * (s + 1) ≤ Fintype.card F ∨
      8 * (s + 1) * (s + 1) ^ 2 ≤ Fintype.card F)
    (hqb : 3200 * (b + 1) ≤ Fintype.card F ∨
      8 * (m + 1) * (b + 1) ^ 2 ≤ Fintype.card F)
    (locations : Fin k → Point F m) (lambda : F → Bit)
    (A : IA → POVM (Coefficients F s) D) (B : IB → POVM F D) (Bob : Fin k → POVM Bit D) :
    ∃ M : POVM (Fin k → Bit) D, EndToEnd.IsProjPOVM M ∧
      EndToEnd.IsProjPOVM (transposePOVM M) ∧
      prob ρ M (transposePOVM M) (· ≠ ·) = 0 ∧
      bitRealExpect ξ (fun i => prob ρ M (Bob i) (fun a y => a i ≠ y)) ≤
        soundnessConstant *
          bitRealExpect (testLaw ξ locations hm hs) (cvyQuantumLoss ρ lambda A B Bob) := by
  let f (draw : BitDraw F k m s) := cvyQuantumLoss ρ lambda A B Bob (testForDraw locations draw)
  let e := bitRealExpect (drawLaw ξ hm hs) f
  let K := lineConstant
  have hK : 0 ≤ K := lineConstant_nonneg
  have hρ : (maxDensity D).PosSemidef := maxDensity_psd
  have hq₁ : 2 * s + 1 ≤ Fintype.card F := half_of_quadratic hqs
  have hq₂ : 2 * b + 1 ≤ Fintype.card F := half_of_quadratic hqb
  have heq : bitRealExpect (testLaw ξ locations hm hs) (cvyQuantumLoss ρ lambda A B Bob) =
      e := by rw [testLaw, bitRealExpect_map]; rfl
  rw [heq]
  obtain ⟨hiO, hiP, hhO, hdO, hhP, hdP, hhZ, hdZ⟩ :=
    branchCosts_le ξ f (fun draw => cvyQuantumLoss_nonneg hρ lambda A B Bob
      (testForDraw locations draw)) hm hs
  let localA (j : J) (l : LocalVerifierSampler.Line F s) := A (.inl (j, l))
  let localB (j : J) (y : Point F s) := B (.inl (j, y))
  let probe (j : J) (t : F) (z : Point F s) := A (.inr (j, t, z))
  let p (_l : LocalVerifierSampler.Line F s) (c : Coefficients F s) :=
    polynomialOfCoefficients s c
  have hlocal (j : J) : bitParamLineLoss ρ (localA j) p (localB j) = cvyInnerAverage f j := by
    simp only [bitParamLineLoss, p, eval_polynomialOfCoefficients, cvyInnerAverage, f,
      testForDraw, cvyQuantumLoss, localA, localB]
  choose P Q hP hQ hPs hQs hPred hGlob hWhole using
    fun j => tracialLineDecoder hs hqs (localA j) p (localB j)
      (fun _ c => polynomialOfCoefficients_degree c)
  have hPr (j : J) :
      (𝔼 y : Point F s, prob ρ (P j) (localB j y) (fun w c => w y ≠ c)) ≤
        K * cvyInnerAverage f j := by
    rw [Fintype.expect_eq_sum_div_card, sum_div, ← hlocal]
    exact hPred j
  have hGl (j : J) : prob ρ (P j) (Q j) (· ≠ ·) ≤ K * cvyInnerAverage f j := by
    rw [← hlocal]
    exact hGlob j
  have hPromote {T R : Type} [Fintype T] [Fintype R] (ω : PMF T) (j : T → J) (t : T → F)
      (read : F → R) (N : T → POVM R D)
      (hi : bitRealExpect ω (fun a => cvyInnerAverage f (j a)) ≤ 4 * e)
      (hh : bitRealExpect ω (fun a => 𝔼 z : Point F s, 𝔼 u : NonzeroParameter F,
        prob ρ (probe (j a) (t a) z) (localB (j a) (probePoint (t a) z u.val))
          (fun c y => coefficientEval s u.val c ≠ y)) ≤ 16 * e)
      (hd : bitRealExpect ω (fun a => 𝔼 z : Point F s, prob ρ (probe (j a) (t a) z) (N a)
        (fun c y => read (coefficientEval s 0 c) ≠ y)) ≤ 16 * e) :
      bitRealExpect ω (fun a =>
        prob ρ (P (j a)) (N a) (fun w y => read (w (momentPoint s (t a))) ≠ y)) ≤
          cvyProbeConstant K * e := by
    refine branch_promote hρ ω hq₁ j t read probe localB P Q N hQs hh hd ?_ ?_
    · calc
        _ ≤ bitRealExpect ω (fun a => K * cvyInnerAverage f (j a)) :=
          realExpect_mono ω fun a => hPr (j a)
        _ = K * bitRealExpect ω (fun a => cvyInnerAverage f (j a)) := realExpect_const_mul _ _ _
        _ ≤ 4 * K * e := by linarith [mul_le_mul_of_nonneg_left hi hK]
    · calc
        _ ≤ bitRealExpect ω (fun a => K * cvyInnerAverage f (j a)) :=
          realExpect_mono ω fun a => hGl (j a)
        _ = K * bitRealExpect ω (fun a => cvyInnerAverage f (j a)) := realExpect_const_mul _ _ _
        _ ≤ 4 * K * e := by linarith [mul_le_mul_of_nonneg_left hi hK]
  let outerB (y : Point F m) := B (.inr y)
  let L (i : Fin k) (v : Point F m) := P (.inr (i, v))
  have ho : (𝔼 l : LocalVerifierSampler.Line F m, 𝔼 t : F,
      prob ρ (P (.inl l)) (outerB (LocalVerifierSampler.point l t))
        (fun a c => a (momentPoint s t) ≠ c)) ≤ cvyProbeConstant K * e := by
    let _ := LocalVerifierSampler.line_nonempty (F := F) hm
    have hl := hPromote (withUniform (bitUniform (LocalVerifierSampler.Line F m)) F)
      (fun a => .inl a.1) Prod.snd id (fun a => outerB (LocalVerifierSampler.point a.1 a.2))
    simp only [realExpect_withUniform, bitRealExpect_uniform, Fintype.expect_const] at hl
    exact hl hiO hhO hdO
  have haway : bitRealExpect ξ (fun i => 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F,
      prob ρ (L i v) (outerB (locations i + t.val • v)) (fun a c => a (momentPoint s t.val) ≠ c)) ≤
        cvyProbeConstant K * e := by
    have hl := hPromote (withUniform (withUniform ξ (Point F m)) (NonzeroParameter F))
      (fun a => .inr a.1) (fun a => a.2.val) id
      (fun a => outerB (locations a.1.1 + a.2.val • a.1.2))
    simp only [realExpect_withUniform, Fintype.expect_const] at hl
    apply hl hiP hhP
    have ht (u : NonzeroParameter F) : (u.val = 0) = False :=
      propext (iff_false_intro u.property)
    simpa only [branchCosts, cvyDirectAverage, f, testForDraw, ht, ite_false,
      cvyQuantumLoss, outerPoint, outerBase, outerStep, outerB, probe, id_eq, e] using hdP
  have hzero : bitRealExpect ξ (fun i => 𝔼 v : Point F m, prob ρ (L i v) (Bob i)
      (fun a c => lambda (a (momentPoint s 0)) ≠ c)) ≤ cvyProbeConstant K * e := by
    have hl := hPromote (withUniform ξ (Point F m)) (fun a => .inr a) (fun _ => 0)
      lambda (fun a => Bob a.1)
    simp only [realExpect_withUniform] at hl
    apply hl hiP hhZ
    simpa only [branchCosts, cvyDirectAverage, f, testForDraw, ite_true,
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
    tracialLineDecoder hm hqb outerA outerPoly outerB (fun _ w => innerPullback_degree w hb)
  have hpred' : (𝔼 y : Point F m, prob ρ P' (outerB y) (fun w c => w y ≠ c)) ≤
      K * cvyProbeConstant K * e := by
    rw [Fintype.expect_eq_sum_div_card, sum_div]
    simpa only [mul_assoc] using hPred'.trans (mul_le_mul_of_nonneg_left houterLoss hK)
  have hglob' : prob ρ P' Q' (· ≠ ·) ≤ K * cvyProbeConstant K * e := by
    simpa only [mul_assoc] using hGlob'.trans (mul_le_mul_of_nonneg_left houterLoss hK)
  obtain ⟨M, hM, hLoss⟩ := finish hρ ξ hq₂ hb locations P' Q' hP' hQs' L
    (fun i v => hPs (.inr (i, v))) outerB Bob lambda haway hpred' hglob' hzero
  have hMt := transpose_isProj M hM
  refine ⟨M, hM, hMt, ?_, hLoss⟩
  have hTT : transposePOVM (transposePOVM M) = M :=
    POVM.ext fun a => Matrix.transpose_transpose _
  simpa only [hTT] using HaltingLCSTracialLine.transpose_agreement (transposePOVM M) hMt

end Papers.LowTotalDegree.BCSHalting.CVY.Weighted
