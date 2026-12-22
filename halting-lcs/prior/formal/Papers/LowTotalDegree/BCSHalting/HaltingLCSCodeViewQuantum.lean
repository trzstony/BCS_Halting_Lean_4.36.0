module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewModel
import Mathlib.Tactic

/-! The same-state codeword measurement from Halting-LCS §3. The theorem
takes the classical ordered-view robustness bound as a separate premise. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeView

open Finset Matrix Cslib.Quantum StrategyMatrix CVY CVY.Weighted
open CVYBase (maxDensity maxDensity_psd maxDensity_pairTrace normTrace)
open MixedBlock (prob)
open RecoveryDistance (prob_mono prob_nonneg prob_map prob_union_le)
open scoped BigOperators ComplexOrder Kronecker

variable {D : Type} [Fintype D] [DecidableEq D]
local notation "ρ" => (maxDensity D)

section Mass
variable {A B : Type} [Fintype A] [Fintype B]

def pairMass (P : POVM A D) (Q : POVM B D) (a : A) (b : B) : ℝ :=
  ((P.effect a ⊗ₖ Q.effect b) * ρ).trace.re

theorem pairMass_eq (P : POVM A D) (Q : POVM B D) (a : A) (b : B) :
    pairMass P Q a b = normTrace ((P.effect a)ᵀ * Q.effect b) := by
  rw [pairMass, ← maxDensity_pairTrace, transpose_transpose]

theorem pairMass_nonneg (P : POVM A D) (Q : POVM B D) (a : A) (b : B) :
    0 ≤ pairMass P Q a b :=
  RecoveryDistance.pair_mass_nonneg maxDensity_psd P Q a b

theorem pairMass_left_sum (P : POVM A D) (Q : POVM B D) (b : B) :
    ∑ a, pairMass P Q a b = normTrace (Q.effect b) := by
  simp only [pairMass_eq, ← map_sum, ← Matrix.sum_mul, ← Matrix.transpose_sum,
    P.sum_effect, transpose_one, Matrix.one_mul]

theorem pairMass_right_sum (P : POVM A D) (Q : POVM B D) (a : A) :
    ∑ b, pairMass P Q a b = normTrace (P.effect a) := by
  simp only [pairMass_eq, ← map_sum, ← Matrix.mul_sum, Q.sum_effect, Matrix.mul_one]
  rw [CVYBase.normTrace_apply, CVYBase.normTrace_apply, Matrix.trace_transpose]

/-- The one-party distribution on the maximally entangled state. -/
def massExpect (P : POVM A D) (f : A → ℝ) : ℝ :=
  ∑ a, normTrace (P.effect a) * f a

theorem massExpect_mono (P : POVM A D) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    massExpect P f ≤ massExpect P g := by
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ?_
  rw [← pairMass_right_sum P P]
  exact sum_nonneg fun b _ => pairMass_nonneg P P a b

theorem massExpect_const_mul (P : POVM A D) (c : ℝ) (f : A → ℝ) :
    massExpect P (fun a => c * f a) = c * massExpect P f := by
  unfold massExpect
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by ring

theorem massExpect_transpose (P : POVM A D) (f : A → ℝ) :
    massExpect (transposePOVM P) f = massExpect P f := by
  simp only [massExpect, transposePOVM, CVYBase.normTrace_apply, Matrix.trace_transpose]

theorem massExpect_comm (P : POVM A D) (p : PMF B) (f : A → B → ℝ) :
    massExpect P (fun a => bitRealExpect p (f a)) =
      bitRealExpect p (fun b => massExpect P (fun a => f a b)) := by
  simp only [massExpect, bitRealExpect, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

theorem left_marginal_event (P : POVM A D) (Q : POVM B D) (bad : A → Prop) [DecidablePred bad] :
    prob ρ P Q (fun a _ => bad a) = massExpect P (fun a => if bad a then 1 else 0) := by
  classical
  unfold prob massExpect
  refine sum_congr rfl fun a _ => ?_
  by_cases h : bad a
  · simp only [h, ite_true, mul_one]
    exact pairMass_right_sum P Q a
  · simp only [h, ite_false, sum_const_zero, mul_zero]

end Mass

variable {k n : ℕ} {R : Type} [Fintype R]

/-- Rejection in the original view check, with one hidden uniform slot and
Bob's actual untagged bit question. -/
def viewLoss (V : Views k R) (p : PMF R) (A : (r : R) → POVM (Word (V.width r)) D)
    (Bob : Fin k → POVM Bit D) : ℝ :=
  bitRealExpect p (fun r => 𝔼 s : Fin (V.width r),
    prob ρ (A r) (Bob (V.index r s)) (fun a y => a s ≠ y))

omit [Fintype R] in
private theorem view_dist_le_endpoint (V : Views k R) (r : R) (A : POVM (Word (V.width r)) D)
    (Q : POVM (Word k) D) (legal : ∀ a, a ∉ V.legal r → A.effect a = 0) :
    massExpect Q (fun table => viewDistance V r (restrict V r table)) ≤
      𝔼 s : Fin (V.width r), prob ρ A Q (fun a table => a s ≠ table (V.index r s)) := by
  classical
  let d (table : Word k) := viewDistance V r (restrict V r table)
  change (∑ table, normTrace (Q.effect table) * d table) ≤ _
  calc
    _ = ∑ table, ∑ a, pairMass A Q a table * d table := by
      exact sum_congr rfl fun table _ => by rw [← sum_mul, pairMass_left_sum]
    _ = ∑ a, ∑ table, pairMass A Q a table * d table := sum_comm
    _ ≤ ∑ a, ∑ table, pairMass A Q a table * distView V r (restrict V r table) a := by
      refine sum_le_sum fun a _ => sum_le_sum fun table _ => ?_
      by_cases ha : a ∈ V.legal r
      · exact mul_le_mul_of_nonneg_left (viewDistance_le V r (restrict V r table) ⟨a, ha⟩)
          (pairMass_nonneg A Q a table)
      · simp only [pairMass_eq, legal a ha, transpose_zero, map_zero, zero_mul]
        exact le_rfl
    _ = _ := by
      simp only [prob, expect_sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun table _ => ?_
      rw [distView, mul_expect]
      apply expect_congr rfl
      intro s _
      by_cases h : a s = table (V.index r s) <;> simp [h, mismatch, restrict, pairMass, ne_comm]

/-- Weighted proximity gives a projective correction to a legal codeword on
the original Hilbert space. Here e is the unmixtured CVY bit-prediction
error budget and v is the unmixtured view-check rejection budget. -/
theorem correct (V : Views k R) (p : PMF R) (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (input : Fin n → Fin k) {K e v : ℝ} (hK : 0 ≤ K)
    (hrob : Robust V p C μ input K) (P : POVM (Word k) D) (hP : EndToEnd.IsProjPOVM P)
    (A : (r : R) → POVM (Word (V.width r)) D)
    (legal : ∀ r a, a ∉ V.legal r → (A r).effect a = 0)
    (Bob : Fin k → POVM Bit D)
    (hbit : bitRealExpect (mixedLaw V p input μ)
      (fun i => prob ρ P (Bob i) (fun a b => a i ≠ b)) ≤ e)
    (hview : viewLoss V p A Bob ≤ v) :
    ∃ M : POVM (Word n) D, EndToEnd.IsProjPOVM M ∧ (∀ a, a ∉ C → M.effect a = 0) ∧
      bitRealExpect μ (fun j => prob ρ M (Bob (input j)) (fun a b => a j ≠ b)) ≤
        K * (3 * (v + 2 * e)) + 2 * e := by
  classical
  let Q := transposePOVM P
  have hQ := transpose_isProj P hP
  let E (i : Fin k) := prob ρ P (Bob i) (fun a b => a i ≠ b)
  have hE (i : Fin k) : 0 ≤ E i := prob_nonneg maxDensity_psd _ _ _
  obtain ⟨hin, hslot⟩ := mixedLaw_controls V p input μ E hE
  have hin' : bitRealExpect μ (E ∘ input) ≤ 2 * e :=
    hin.trans (mul_le_mul_of_nonneg_left hbit (by norm_num))
  have hslot' : bitRealExpect (slotLaw V p) E ≤ 2 * e :=
    hslot.trans (mul_le_mul_of_nonneg_left hbit (by norm_num))
  have hTT : transposePOVM Q = P := POVM.ext fun a => Matrix.transpose_transpose _
  have hglobal : prob ρ P Q (· ≠ ·) = 0 := by
    simpa only [hTT] using HaltingLCSTracialLine.transpose_agreement Q hQ
  let W (r : R) (s : Fin (V.width r)) :=
    prob ρ (A r) (Bob (V.index r s)) (fun a b => a s ≠ b)
  let Z (r : R) (s : Fin (V.width r)) :=
    prob ρ (A r) Q (fun a table => a s ≠ table (V.index r s))
  have hpoint (r : R) (s : Fin (V.width r)) :
      Z r s ≤ 3 * (W r s + E (V.index r s)) := by
    have hc := cvyReadoutChain maxDensity_psd (A r) P (Bob (V.index r s)) Q
      (fun a => a s) (fun a => a (V.index r s)) id (fun a => a (V.index r s))
    have hz : prob ρ P Q (fun a b => a (V.index r s) ≠ b (V.index r s)) = 0 := by
      apply le_antisymm _ (prob_nonneg maxDensity_psd _ _ _)
      rw [← hglobal]
      exact prob_mono maxDensity_psd _ _ (fun _ _ hn he => hn (congrFun he _))
    simpa only [id_eq, hz, add_zero, Z, W, E, ne_comm] using hc
  have hZ : bitRealExpect p (fun r => 𝔼 s : Fin (V.width r), Z r s) ≤ 3 * (v + 2 * e) := by
    calc
      _ ≤ bitRealExpect p (fun r => 𝔼 s : Fin (V.width r),
          3 * (W r s + E (V.index r s))) :=
        realExpect_mono p fun r => expect_le_expect fun s _ => hpoint r s
      _ = 3 * (viewLoss V p A Bob + bitRealExpect (slotLaw V p) E) := by
        rw [expect_slotLaw]
        simp only [viewLoss, W, ← mul_expect, expect_add_distrib,
          realExpect_const_mul, realExpect_add]
      _ ≤ _ := by linarith only [hview, hslot']
  have hprox : massExpect P (fun table => inputDistance C μ (table ∘ input)) ≤
      K * (3 * (v + 2 * e)) := by
    let d (table : Word k) (r : R) := viewDistance V r (restrict V r table)
    rw [← massExpect_transpose]
    calc
      _ ≤ massExpect Q (fun table => K * bitRealExpect p (d table)) :=
        massExpect_mono Q hrob
      _ = K * bitRealExpect p (fun r => massExpect Q (fun table => d table r)) := by
        rw [massExpect_const_mul, massExpect_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact (realExpect_mono p fun r => view_dist_le_endpoint V r (A r) Q (legal r)).trans hZ
  let decode (table : Word k) : Word n := (nearest C μ (table ∘ input)).val
  let M := mapOutcome decode P
  refine ⟨M, mapOutcome_isProj decode P hP, ?_, ?_⟩
  · intro a ha
    exact mapOutcome_effect_zero _ _ _ fun t ht => ha (ht ▸ (nearest C μ (t ∘ input)).property)
  · have hdecode (j : Fin n) :
        prob ρ M (Bob (input j)) (fun a b => a j ≠ b) ≤
          massExpect P (fun table => mismatch (decode table j) (table (input j))) +
            E (input j) := by
      have hp := prob_map maxDensity_psd P (Bob (input j)) decode id (fun a b => a j ≠ b)
      simp only [mapOutcome_id, id_eq] at hp
      change prob ρ M _ _ = _ at hp
      have hmarg := left_marginal_event P (Bob (input j))
        (fun table => decode table j ≠ table (input j))
      have hm : massExpect P (fun table => mismatch (decode table j) (table (input j))) =
          prob ρ P (Bob (input j)) (fun table _ => decode table j ≠ table (input j)) := by
        rw [hmarg]
        congr 1
      rw [hp, hm]
      exact prob_union_le maxDensity_psd _ _ fun table b hn => by
        by_cases he : decode table j = table (input j)
        · exact Or.inr (fun h => hn (he.trans h))
        · exact Or.inl he
    calc
      _ ≤ bitRealExpect μ (fun j =>
          massExpect P (fun table => mismatch (decode table j) (table (input j))) + E (input j)) :=
        realExpect_mono μ hdecode
      _ = massExpect P (fun table => inputDistance C μ (table ∘ input)) +
          bitRealExpect μ (E ∘ input) := by
        rw [realExpect_add, ← massExpect_comm]
        congr 1
        apply congrArg (massExpect P)
        funext table
        unfold inputDistance distPMF
        apply congrArg (bitRealExpect μ)
        funext j
        simp only [decode, mismatch, Function.comp_apply, ne_comm]
      _ ≤ _ := add_le_add hprox hin'

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeView
