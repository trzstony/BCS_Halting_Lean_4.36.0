module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSTracialLine
import Mathlib.Tactic

/-! Halting-LCS §2: a maximally entangled specialization of the previously
verified original-space affine line decoder. The two output measurements
are one projective measurement and its physical transpose. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracial

set_option exponentiation.threshold 512

open Matrix Finset Cslib.Quantum StrategyMatrix FilterIteration
open CVYBase (maxDensity maxDensity_psd maxDensity_trace maxDensity_pairTrace normTrace)
open MixedBlock (prob)
open RecoveryDistance (prob_map prob_mono prob_nonneg)
open scoped BigOperators ComplexOrder Kronecker

section Line

variable {F D : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
  {m d : ℕ}

local notation "X" => (Fin m → F)
local notation "W" => (X → F)
local notation "ρ" => (maxDensity D)
local notation "μ" => (EndToEnd.lineLaw (F := F) (m := m))
local notation "C" => (EndToEnd.code F m d)

private theorem line_loss_nonneg (hm : 1 ≤ m)
    (A : Finset X → POVM W D) (B : X → POVM F D) : 0 ≤ MixedBlock.loss ρ μ A B := by
  exact sum_nonneg fun _ _ => mul_nonneg (query_nonneg (EndToEnd.lineLaw_isPairLaw hm) _)
    (prob_nonneg maxDensity_psd _ _ _)

/-- A symbolic majorant. Abstracting over the base prevents the kernel
from trying to normalize a gigantic natural numeral. -/
theorem exists_incidence_bound (B : ℕ) (hB : 100 ≤ B) :
    ∃ E : ℕ, 100 ≤ E ∧ ∀ q m : ℕ, q ≤ B → m ≤ B →
      q^m * q^m * q ≤ E := by
  have hpos : 0 < B := by omega
  have hp : 1 ≤ B ^ B := Nat.pow_pos hpos
  refine ⟨B^B * B^B * B, ?_, ?_⟩
  · calc
      100 ≤ B := hB
      _ = 1 * 1 * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hp)
  · intro q m hq hm
    have hp' : q^m ≤ B^B :=
      (Nat.pow_le_pow_left hq m).trans (Nat.pow_le_pow_right hpos hm)
    exact Nat.mul_le_mul (Nat.mul_le_mul hp' hp') hq

/-- Fixed absolute bound on incidences in the exceptional field range. -/
def exceptionalIncidences : ℕ :=
  Classical.choose (exists_incidence_bound 20480000 (by omega))

private theorem exceptionalIncidences_spec : 100 ≤ exceptionalIncidences ∧
    ∀ q m : ℕ, q ≤ 20480000 → m ≤ 20480000 →
      q^m * q^m * q ≤ exceptionalIncidences :=
  Classical.choose_spec (exists_incidence_bound 20480000 (by omega))

private theorem exceptionalIncidences_pos : 0 < exceptionalIncidences :=
  (by omega : 0 < 100).trans_le exceptionalIncidences_spec.1

private theorem hundred_le_exceptionalIncidences : 100 ≤ exceptionalIncidences :=
  exceptionalIncidences_spec.1

omit [Field F] [DecidableEq F] in
private theorem quadratic_implies_half (hq : (max m (2 * d + 1) ≤ Fintype.card F ∧ (d + 1)^2 ≤ 2 * Fintype.card F)) :
    2 * d + 1 ≤ Fintype.card F := by
  exact (le_max_right m (2 * d + 1)).trans hq.1

private theorem exceptional_incidence_bound
    (hlow : (max m (2 * d + 1) ≤ Fintype.card F ∧ (d + 1)^2 ≤ 2 * Fintype.card F))
    (hhigh : Fintype.card F < 3200 * (d + 1)) :
    (EndToEnd.lines (F := F) (m := m)).card * Fintype.card F ≤ exceptionalIncidences := by
  let q := Fintype.card F
  have hh : (d + 1) * (d + 1) < 6400 * (d + 1) := by
    have ha : (d + 1)^2 ≤ 2*q := hlow.2
    have hb : 2*q < 6400*(d+1) := by omega
    rw [pow_two] at ha
    exact ha.trans_lt hb
  have hs : d + 1 < 6400 := by
    exact Nat.lt_of_not_ge fun he =>
      (Nat.not_le_of_gt hh) (Nat.mul_le_mul_right (d+1) he)
  have hhigh' : q < 3200 * (d+1) := hhigh
  have hq : q ≤ 20480000 := by omega
  have hm : m ≤ 20480000 := (le_max_left m (2*d+1)).trans (hlow.1.trans hq)
  have hN : (EndToEnd.lines (F := F) (m := m)).card ≤ q ^ m * q ^ m := by
    unfold EndToEnd.lines
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    simp [q]
  exact (Nat.mul_le_mul_right q hN).trans (exceptionalIncidences_spec.2 q m hq hm)

/-- Positive uniform incidence loss has an absolute lower bound in the
finite exceptional range. At zero loss the imported interpolation theorem
applies exactly, without discarding any words or enlarging the degree. -/
theorem exceptional_classical (hm : 1 ≤ m)
    (hlow : (max m (2 * d + 1) ≤ Fintype.card F ∧ (d + 1)^2 ≤ 2 * Fintype.card F))
    (hhigh : Fintype.card F < 3200 * (d + 1)) :
    EndToEnd.Classical C μ (exceptionalIncidences : ℝ) := by
  classical
  intro g hg f
  let L := EndToEnd.loss μ g f
  change ∃ P ∈ C, ((univ.filter fun x => P x ≠ f x).card : ℝ) / Fintype.card X ≤
    (exceptionalIncidences : ℝ) * L
  by_cases hzero : L = 0
  · have hf := EndToEnd.mem_code_of_zero_line_loss hm (quadratic_implies_half hlow) g hg f hzero
    exact ⟨f, hf, by simp [hzero]⟩
  · have he : ∃ S ∈ EndToEnd.lines, (S.filter (fun x => g S x ≠ f x)).Nonempty := by
      by_contra! he
      apply hzero
      unfold L EndToEnd.loss
      refine sum_eq_zero fun S _ => ?_
      by_cases hs : S ∈ EndToEnd.lines
      · simp only [he S hs, card_empty, Nat.cast_zero, zero_div, mul_zero]
      · simp only [EndToEnd.lineLaw, ite_eq_right hs, zero_mul]
    obtain ⟨S, hS, hx⟩ := he
    obtain ⟨a, v, hv, hSv⟩ := EndToEnd.mem_lines.mp hS
    have hSsize : S.card = Fintype.card F := by rw [← hSv, EndToEnd.card_line hv]
    have hden : (0 : ℝ) < (EndToEnd.lines (F := F) (m := m)).card := by
      exact_mod_cast card_pos.mpr ⟨S, hS⟩
    have hq : (0 : ℝ) < Fintype.card F := by positivity
    have hnum : (1 : ℝ) ≤ (S.filter (fun x => g S x ≠ f x)).card := by
      exact_mod_cast card_pos.mpr hx
    have hE : (0 : ℝ) < exceptionalIncidences := by exact_mod_cast exceptionalIncidences_pos
    have hE' : (↑(EndToEnd.lines (F := F) (m := m)).card : ℝ) * Fintype.card F ≤
        exceptionalIncidences := by exact_mod_cast exceptional_incidence_bound hlow hhigh
    have hlower : 1 / ((EndToEnd.lines (F := F) (m := m)).card * (Fintype.card F : ℝ)) ≤ L := by
      calc
        _ = (1 / (EndToEnd.lines (F := F) (m := m)).card : ℝ) * (1 / Fintype.card F) := by
          field_simp
        _ ≤ μ S * (((S.filter (fun x => g S x ≠ f x)).card : ℝ) / S.card) := by
          rw [EndToEnd.lineLaw, ite_eq_left hS, hSsize]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hnum hq.le) (by positivity)
        _ ≤ L := by
          unfold L EndToEnd.loss
          have hterm (T : Finset X) :
              0 ≤ μ T * (((T.filter (fun x => g T x ≠ f x)).card : ℝ) / T.card) :=
            mul_nonneg ((EndToEnd.lineLaw_isPairLaw hm).nonneg T) (by positivity)
          exact single_le_sum (fun T _ => hterm T) (mem_univ S)
    have hlarge : (1 : ℝ) ≤ (exceptionalIncidences : ℝ) * L := by
      have hr := (one_div_le_one_div_of_le (mul_pos hden hq) hE').trans hlower
      simpa only [mul_comm] using (div_le_iff₀ hE).mp hr
    obtain ⟨P, hP⟩ := EndToEnd.code_nonempty (F := F) (m := m) d
    refine ⟨P, hP, le_trans ?_ hlarge⟩
    have hcard : (0 : ℝ) < Fintype.card X := by positivity
    apply (div_le_iff₀ hcard).mpr
    simp only [one_mul, ← card_univ (α := X)]
    exact_mod_cast card_filter_le _ _

/-- One fixed classical constant for both field-size arms, including
when the ambient point dimension or the polynomial degree grows. -/
theorem classical_either (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨
      (max m (2 * d + 1) ≤ Fintype.card F ∧ (d + 1)^2 ≤ 2 * Fintype.card F)) :
    EndToEnd.Classical C μ (exceptionalIncidences : ℝ) := by
  by_cases hh : 3200 * (d + 1) ≤ Fintype.card F
  · exact classical_le (EndToEnd.lineLaw_isPairLaw hm).nonneg
      (by exact_mod_cast hundred_le_exceptionalIncidences)
      (EndToEnd.affine_line_classical_absolute hm hh)
  · exact exceptional_classical hm (hq.resolve_left hh) (Nat.lt_of_not_ge hh)

/-- Halting-LCS Theorem `thm:trace`, in its finite polynomial-function presentation.
Both alternatives share C = 3200 and a single absolute K independent of
the field, degree, point dimension, and Hilbert space dimension. -/
theorem either [Nonempty D] (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨
      (max m (2 * d + 1) ≤ Fintype.card F ∧ (d + 1)^2 ≤ 2 * Fintype.card F))
    (A : Finset X → POVM W D) (B : X → POVM F D)
    (hLegal : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g → (A S).effect g = 0) :
    HaltingLCSTracialLine.Bounds (d := d) A B (6 * sharpBlockConstant exceptionalIncidences)
      (MixedBlock.loss ρ μ A B) := by
  have hhalf : 2 * d + 1 ≤ Fintype.card F :=
    hq.elim (fun h => by omega) quadratic_implies_half
  have hR : (1 : ℝ) ≤ exceptionalIncidences := by
    exact_mod_cast (show 1 ≤ exceptionalIncidences from exceptionalIncidences_pos)
  apply HaltingLCSTracialLine.of_threeBounds A B
  · exact mul_nonneg (by unfold sharpBlockConstant; positivity) (line_loss_nonneg hm A B)
  · exact sharp_line_with_R hm hhalf _ hR (classical_either hm hq)
      maxDensity_psd maxDensity_trace A B hLegal

section Parameters

variable {U : Type} [Fintype U]

local notation "Line" => LocalVerifierSampler.Line F m

/-- Literal form of Halting-LCS Theorem `thm:trace`: arbitrary POVMs of legal
univariate answers at uniform lines and the uniform hidden point. The
decoder is a projective measurement with polynomial readout on the
unchanged local space; its physical transpose gives Alice's decoder. -/
theorem polynomial_decoder [Nonempty D] (hm : 0 < m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨
      (max m (2 * d + 1) ≤ Fintype.card F ∧ (d + 1)^2 ≤ 2 * Fintype.card F))
    (A : Line → POVM U D) (p : Line → U → Polynomial F) (B : X → POVM F D)
    (hp : ∀ l u, (p l u).natDegree ≤ d) :
    let K := 6 * sharpBlockConstant exceptionalIncidences
    let δ := CVY.bitParamLineLoss ρ A p B
    ∃ Q : POVM W D,
      EndToEnd.IsProjPOVM Q ∧ EndToEnd.IsProjPOVM (transposePOVM Q) ∧
      (∀ w ∉ C, Q.effect w = 0) ∧
      (∀ w : W, (CVY.cvyWordPolynomial d w).totalDegree ≤ d) ∧
      prob ρ (transposePOVM Q) Q
        (fun w w' => CVY.cvyWordPolynomial d w ≠ CVY.cvyWordPolynomial d w') = 0 ∧
      (𝔼 x : X, prob ρ (transposePOVM Q) (B x)
        (fun w a => MvPolynomial.eval x (CVY.cvyWordPolynomial d w) ≠ a)) ≤ K * δ ∧
      HaltingLCSTracialLine.paramPointError (d := d) A p Q ≤ K * δ ∧
      (𝔼 l : Line, prob ρ (A l) Q (fun u w => p l u ≠
        restrictLine (CVY.cvyWordPolynomial d w) (LocalVerifierSampler.base l)
          (LocalVerifierSampler.direction l))) ≤ K * δ := by
  classical
  have hd : d < Fintype.card F :=
    hq.elim (fun h => by omega) (fun h => by have := quadratic_implies_half h; omega)
  have ht := either hm hq (CVY.bitLinePOVM hm A p) B (CVY.bitLinePOVM_legal hm A p hp)
  rw [CVY.bitParamLineLoss_eq maxDensity_psd hm A p B] at ht
  obtain ⟨Q, hQ, hQs, hP, hPs, h0, h1, h2, h3⟩ := ht
  refine ⟨Q, hQ, hP, hQs, CVY.cvyWordPolynomial_degree d, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm _ (prob_nonneg maxDensity_psd _ _ _)
    rw [← h0]
    exact prob_mono maxDensity_psd _ _ (fun _ _ hp he => hp (congrArg (CVY.cvyWordPolynomial d) he))
  · rwa [← CVY.cvyPointExpectation_eq (transposePOVM Q) B hPs]
  · rwa [← HaltingLCSTracialLine.paramPointError_eq hm A p Q hQs]
  · rw [← CVY.cvyWholeLineExpectation maxDensity_psd hm hd A p hp Q hQs]
    exact h3

end Parameters

end Line

end Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracial

#print axioms Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracial.polynomial_decoder
