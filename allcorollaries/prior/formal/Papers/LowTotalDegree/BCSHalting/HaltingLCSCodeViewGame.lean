module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewQuantum
import Mathlib.Tactic

/-! The literal mixed CVY/view experiment for the code correction.
Bob's bit question is untagged and is shared across the two branches. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeView

open Finset Matrix Cslib.Quantum CVY CVY.Weighted
open CVYBase (maxDensity maxDensity_psd)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder

variable {F D R : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype R]
  [Fintype D] [DecidableEq D] [Nonempty D] {k n m s b : ℕ}

local notation "ρ" => (maxDensity D)

abbrev CombinedTest (V : Views k R) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m s : ℕ) := BitTest F k m s ⊕ (Σ r : R, Fin (V.width r))

/-- A private combined draw: half the weighted bit-game tests and half
the outer view/hidden-slot draws. -/
def combinedLaw (V : Views k R) (p : PMF R) (ξ : PMF (Fin k))
    (locations : Fin k → Point F m) (hm : 0 < m) (hs : 0 < s) :
    PMF (CombinedTest V F m s) :=
  (bitUniform Bool).bind (fun branch =>
    if branch then (testLaw ξ locations hm hs).map Sum.inl
    else p.bind fun r =>
      letI : Nonempty (Fin (V.width r)) := ⟨⟨0, V.positive r⟩⟩
      (bitUniform (Fin (V.width r))).map fun slot => Sum.inr ⟨r, slot⟩)

/-- In particular there is no branch tag attached to a designated bit
question, whether it came from CVY or a sampled view. -/
def combinedBob (V : Views k R) : CombinedTest V F m s → BobQuestion F k m s
  | .inl t => testBob t
  | .inr ⟨r, j⟩ => .inr (V.index r j)

def combinedAlice (V : Views k R) :
    CombinedTest V F m s → AliceQuestion F k m s ⊕ R
  | .inl t => .inl (testAlice t)
  | .inr ⟨r, _⟩ => .inr r

def combinedReject (V : Views k R) (lambda : F → Bit)
    (A : AliceQuestion F k m s → POVM (Coefficients F s) D)
    (B : BobFieldQuestion F k m s → POVM F D) (Bob : Fin k → POVM Bit D)
    (L : (r : R) → POVM (Word (V.width r)) D) : CombinedTest V F m s → ℝ
  | .inl t => cvyQuantumLoss ρ lambda A B Bob t
  | .inr ⟨r, i⟩ => prob ρ (L r) (Bob (V.index r i)) (fun a y => a i ≠ y)

omit [Nonempty D] in
theorem combinedReject_mean (V : Views k R) (p : PMF R) (ξ : PMF (Fin k))
    (locations : Fin k → Point F m) (hm : 0 < m) (hs : 0 < s) (lambda : F → Bit)
    (A : AliceQuestion F k m s → POVM (Coefficients F s) D)
    (B : BobFieldQuestion F k m s → POVM F D) (Bob : Fin k → POVM Bit D)
    (L : (r : R) → POVM (Word (V.width r)) D) :
    bitRealExpect (combinedLaw V p ξ locations hm hs) (combinedReject V lambda A B Bob L) =
      (bitRealExpect (testLaw ξ locations hm hs) (cvyQuantumLoss ρ lambda A B Bob) +
        viewLoss V p L Bob) / 2 := by
  rw [combinedLaw, bitRealExpect_fair]
  simp only [ite_true, Bool.false_eq_true, ite_false, bitRealExpect_map, bitRealExpect_bind,
    bitRealExpect_uniform, Function.comp_apply, viewLoss, combinedReject]
  rfl

/-- End-to-end quantum correction on the original mixed comparison law,
conditional only on the classical robust view interface. -/
theorem correct_from_game (V : Views k R) (p : PMF R) (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (input : Fin n → Fin k) {K : ℝ} (hK : 0 ≤ K)
    (hrob : Robust V p C μ input K) (hm : 0 < m) (hs : 0 < s)
    (hb : s * 2 ^ (s - 1) ≤ b)
    (hqs : 3200 * (s + 1) ≤ Fintype.card F ∨
      8 * (s + 1) * (s + 1) ^ 2 ≤ Fintype.card F)
    (hqb : 3200 * (b + 1) ≤ Fintype.card F ∨
      8 * (m + 1) * (b + 1) ^ 2 ≤ Fintype.card F)
    (locations : Fin k → Point F m) (lambda : F → Bit)
    (A : AliceQuestion F k m s → POVM (Coefficients F s) D)
    (B : BobFieldQuestion F k m s → POVM F D) (Bob : Fin k → POVM Bit D)
    (L : (r : R) → POVM (Word (V.width r)) D)
    (legal : ∀ r a, a ∉ V.legal r → (L r).effect a = 0) :
    let ξ := mixedLaw V p input μ
    let δ := bitRealExpect (combinedLaw V p ξ locations hm hs) (combinedReject V lambda A B Bob L)
    ∃ M : POVM (Word n) D, EndToEnd.IsProjPOVM M ∧ (∀ a, a ∉ C → M.effect a = 0) ∧
      bitRealExpect μ (fun j => prob ρ M (Bob (input j)) (fun a b => a j ≠ b)) ≤
        (6 * K + (12 * K + 4) * soundnessConstant) * δ := by
  let ξ := mixedLaw V p input μ
  let e := bitRealExpect (testLaw ξ locations hm hs) (cvyQuantumLoss ρ lambda A B Bob)
  let v := viewLoss V p L Bob
  let δ := bitRealExpect (combinedLaw V p ξ locations hm hs) (combinedReject V lambda A B Bob L)
  have hsum : δ = (e + v) / 2 := combinedReject_mean V p ξ locations hm hs lambda A B Bob L
  have he₀ : 0 ≤ e := realExpect_nonneg _ fun t => cvyQuantumLoss_nonneg maxDensity_psd _ _ _ _ t
  have hv₀ : 0 ≤ v :=
    realExpect_nonneg _ fun _ => expect_nonneg fun _ _ =>
      RecoveryDistance.prob_nonneg maxDensity_psd _ _ _
  have he : e ≤ 2 * δ := by linarith only [hsum, hv₀]
  have hv : v ≤ 2 * δ := by linarith only [hsum, he₀]
  have hC : 0 ≤ soundnessConstant := by
    have hline := lineConstant_nonneg
    unfold soundnessConstant cvyProbeConstant
    positivity
  obtain ⟨P, hP, _, _, hbit⟩ :=
    soundness ξ hm hs hb hqs hqb locations lambda A B Bob
  have hbit' : bitRealExpect ξ (fun i => prob ρ P (Bob i) (fun a y => a i ≠ y)) ≤
      2 * soundnessConstant * δ := by
    change _ ≤ soundnessConstant * e at hbit
    exact hbit.trans (by nlinarith only [mul_le_mul_of_nonneg_left he hC])
  obtain ⟨M, hM, hMlegal, hLoss⟩ := correct V p C μ input hK hrob P hP L legal Bob hbit' hv
  refine ⟨M, hM, hMlegal, hLoss.trans ?_⟩
  apply le_of_eq
  ring

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeView
