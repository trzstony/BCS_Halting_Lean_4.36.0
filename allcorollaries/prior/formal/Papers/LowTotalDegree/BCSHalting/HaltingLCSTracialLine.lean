module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseMetric
public import Papers.LowTotalDegree.BCSHalting.SharpLine
public import Papers.LowTotalDegree.BCSHalting.CVYBitPolynomialDecoder
public import Papers.LowTotalDegree.StrategyDilation
public import Papers.LowTotalDegree.ExactLine
import Mathlib.Tactic

/-! Halting-LCS §2: a maximally entangled specialization of the previously
verified original-space affine line decoder. The two output measurements
are one projective measurement and its physical transpose. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSTracialLine

set_option exponentiation.threshold 512

open Matrix Finset Cslib.Quantum StrategyMatrix FilterIteration
open CVYBase (maxDensity maxDensity_psd maxDensity_trace maxDensity_pairTrace normTrace)
open MixedBlock (prob)
open RecoveryDistance (prob_map prob_mono prob_nonneg)
open scoped BigOperators ComplexOrder Kronecker

section Transpose

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A]

/-- A projective measurement and its physical transpose always agree on
the original maximally entangled state. -/
theorem transpose_agreement (Q : POVM A D) (hQ : EndToEnd.IsProjPOVM Q) :
    prob (maxDensity D) (transposePOVM Q) Q (· ≠ ·) = 0 := by
  classical
  simp only [prob, transposePOVM, maxDensity_pairTrace]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases hab : a = b
  · simp only [hab, ne_self_iff_false, ite_false]
  · rw [ite_eq_left hab, Round.orth_of_sum_one
      (fun a => ⟨(Q.posSemidef a).isHermitian.eq, hQ a⟩) Q.sum_effect a b hab, map_zero]

end Transpose

section Line

variable {F D : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
  {m d : ℕ}

local notation "X" => (Fin m → F)
local notation "W" => (X → F)
local notation "ρ" => (maxDensity D)
local notation "μ" => (EndToEnd.lineLaw (F := F) (m := m))
local notation "C" => (EndToEnd.code F m d)

/-- The probability of disagreement at the hidden random point, with
a single fixed Bob decoder and the true uniform line-incidence law. -/
def linePointError (A : Finset X → POVM W D) (Q : POVM W D) : ℝ :=
  ∑ j : Finset X × X, queryWeight μ j * prob ρ (A j.1) Q (fun g w => g j.2 ≠ w j.2)

/-- Whole-line disagreement, comparing the actual pair of outcomes only. -/
def wholeLineError (A : Finset X → POVM W D) (Q : POVM W D) : ℝ :=
  ∑ S, μ S * prob ρ (A S) Q (fun g w => ∃ z ∈ S, g z ≠ w z)

/-- Failure at a sampled point is a subevent of failure anywhere on its line. -/
theorem linePointError_le_wholeLineError (A : Finset X → POVM W D)
    (Q : POVM W D) : linePointError A Q ≤ wholeLineError A Q := by
  classical
  unfold linePointError wholeLineError
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun S _ => ?_
  let e := prob ρ (A S) Q (fun g w => ∃ z ∈ S, g z ≠ w z)
  have hrow : (∑ x : X, queryWeight μ (S, x)) = μ S := by
    simp only [queryWeight, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_boole]
    have hfilter : (univ.filter fun x => x ∈ S) = S := by ext x; simp
    rw [hfilter]
    by_cases hs : S ∈ EndToEnd.lines
    · obtain ⟨a, v, hv, rfl⟩ := EndToEnd.mem_lines.mp hs
      rw [EndToEnd.card_line hv, div_self (by positivity : (Fintype.card F : ℝ) ≠ 0), mul_one]
    · simp only [EndToEnd.lineLaw, ite_eq_right hs, zero_mul]
  calc
    _ ≤ ∑ x : X, queryWeight μ (S, x) * e := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ S
      · apply mul_le_mul_of_nonneg_left
          (prob_mono maxDensity_psd _ _ fun g w he => ⟨x, hx, he⟩)
        simp only [queryWeight, ite_eq_left hx]
        exact mul_nonneg (by unfold EndToEnd.lineLaw; split <;> positivity) (by positivity)
      · simp only [queryWeight, ite_eq_right hx, zero_div, mul_zero, zero_mul, le_refl]
    _ = _ := by rw [← Finset.sum_mul, hrow]

/-- Exact two-sided statement; Alice's decoder is definitionally the
transpose of Bob's. The finite evaluation-word form of the output has
nonzero effects only on degree-at-most-d polynomial words. -/
def Bounds (A : Finset X → POVM W D) (B : X → POVM F D) (K δ : ℝ) : Prop :=
  ∃ Q : POVM W D,
    EndToEnd.IsProjPOVM Q ∧ (∀ w ∉ C, Q.effect w = 0) ∧
    EndToEnd.IsProjPOVM (transposePOVM Q) ∧
    (∀ w ∉ C, (transposePOVM Q).effect w = 0) ∧
    prob ρ (transposePOVM Q) Q (· ≠ ·) = 0 ∧
    (∑ x, prob ρ (transposePOVM Q) (B x) (fun w y => w x ≠ y) / Fintype.card X) ≤ K * δ ∧
    linePointError A Q ≤ K * δ ∧
    wholeLineError A Q ≤ K * δ

set_option maxHeartbeats 800000 in
-- Unfolding the finite POVM interfaces in the averaged chain needs additional elaboration fuel.
/-- Projective equality persists under point evaluation, and the
three-link opposite-side comparison controls the replacement of the
old Alice decoder by the transpose of the old Bob decoder. -/
theorem of_threeBounds (A : Finset X → POVM W D) (B : X → POVM F D)
    {K δ : ℝ} (hKδ : 0 ≤ K * δ)
    (h : MixedBlock.ThreeBounds ρ C μ A B K δ) : Bounds (d := d) A B (6 * K) δ := by
  classical
  obtain ⟨P, Q, _, hQ, _, hQcode, hP, hPQ, hline⟩ := h
  have hwhole : wholeLineError A Q ≤ K * δ := hline
  have hQ₀ := transpose_agreement Q hQ
  refine ⟨Q, hQ, hQcode, transpose_isProj Q hQ, ?_, hQ₀, ?_, ?_, ?_⟩
  · intro w hw
    change (Q.effect w)ᵀ = 0
    rw [hQcode w hw, transpose_zero]
  · have hpoint (x : X) :
        prob ρ (transposePOVM Q) (B x) (fun w y => w x ≠ y) ≤
          3 * (prob ρ P Q (· ≠ ·) + prob ρ P (B x) (fun w y => w x ≠ y)) := by
      let ev (w : W) := w x
      have hmono (M : POVM W D) : prob ρ M Q (fun a b => ev a ≠ ev b) ≤
          prob ρ M Q (· ≠ ·) :=
        prob_mono maxDensity_psd M Q (fun _ _ he hn => he (congrArg ev hn))
      have hz : prob ρ (transposePOVM Q) Q (fun a b => ev a ≠ ev b) = 0 :=
        le_antisymm ((hmono _).trans_eq hQ₀) (prob_nonneg maxDensity_psd _ _ _)
      have hc := CVY.cvyReadoutChain maxDensity_psd (transposePOVM Q) P Q (B x) ev ev ev id
      simp only [id_eq, hz, zero_add] at hc
      let a := prob ρ P Q (fun a b => ev a ≠ ev b)
      let b := prob ρ P Q (· ≠ ·)
      let c := prob ρ P (B x) (fun w y => w x ≠ y)
      let f := prob ρ (transposePOVM Q) (B x) (fun w y => w x ≠ y)
      change f ≤ 3 * (a + c) at hc
      have hle : a ≤ b := hmono P
      change f ≤ 3 * (b + c)
      linarith only [hc, hle]
    have havg := sum_le_sum fun x (_ : x ∈ (univ : Finset X)) =>
      div_le_div_of_nonneg_right (hpoint x) (by positivity : 0 ≤ (Fintype.card X : ℝ))
    have hcard : (Fintype.card X : ℝ) ≠ 0 := by positivity
    have hsum :
        (∑ x : X, 3 * (prob ρ P Q (· ≠ ·) +
          prob ρ P (B x) (fun w y => w x ≠ y)) / Fintype.card X) =
          3 * (prob ρ P Q (· ≠ ·) +
            ∑ x : X, prob ρ P (B x) (fun w y => w x ≠ y) / Fintype.card X) := by
      simp only [mul_div_assoc, ← Finset.mul_sum, add_div, sum_add_distrib,
        sum_const, card_univ, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hcard]
    rw [hsum] at havg
    exact havg.trans (by rw [mul_assoc]; linarith only [hPQ, hP])
  · exact (linePointError_le_wholeLineError A Q).trans
      (hwhole.trans (by rw [mul_assoc]; linarith only [hKδ]))
  · exact hwhole.trans (by rw [mul_assoc]; linarith only [hKδ])

private theorem line_loss_nonneg (hm : 1 ≤ m)
    (A : Finset X → POVM W D) (B : X → POVM F D) : 0 ≤ MixedBlock.loss ρ μ A B := by
  exact sum_nonneg fun _ _ => mul_nonneg (query_nonneg (EndToEnd.lineLaw_isPairLaw hm) _)
    (prob_nonneg maxDensity_psd _ _ _)

/-- First field-size arm of Halting-LCS Theorem `thm:trace`. -/
theorem absolute [Nonempty D] (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (A : Finset X → POVM W D) (B : X → POVM F D)
    (hLegal : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g → (A S).effect g = 0) :
    Bounds (d := d) A B (6 * sharpBlockConstant 100) (MixedBlock.loss ρ μ A B) := by
  apply of_threeBounds A B
  · exact mul_nonneg (by unfold sharpBlockConstant; positivity) (line_loss_nonneg hm A B)
  · exact sharp_line_absolute hm hq maxDensity_psd maxDensity_trace A B hLegal

/-- Fixed absolute bound on incidences in the exceptional field range. -/
def exceptionalIncidences : ℕ := 1280000 ^ 400 * 1280000 ^ 400 * 1280000

private theorem exceptionalIncidences_pos : 0 < exceptionalIncidences := by
  unfold exceptionalIncidences
  positivity

private theorem hundred_le_exceptionalIncidences : 100 ≤ exceptionalIncidences := by
  have hpow : 1 ≤ (1280000 : ℕ) ^ 400 := (show 0 < (1280000 : ℕ) ^ 400 by positivity)
  unfold exceptionalIncidences
  calc
    100 ≤ 1280000 := by omega
    _ = 1 * 1 * 1280000 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow hpow)

omit [Field F] [DecidableEq F] in
private theorem quadratic_implies_half (hq : 8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F) :
    2 * d + 1 ≤ Fintype.card F := by
  calc
    2 * d + 1 ≤ 8 * (d + 1) := by omega
    _ = (8 * (d + 1)) * (1 * 1) := by simp
    _ ≤ (8 * (d + 1)) * ((m + 1) * (d + 1)) := by gcongr <;> omega
    _ = 8 * (m + 1) * (d + 1) ^ 2 := by ring
    _ ≤ _ := hq

private theorem exceptional_incidence_bound
    (hlow : 8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F)
    (hhigh : Fintype.card F < 3200 * (d + 1)) :
    (EndToEnd.lines (F := F) (m := m)).card * Fintype.card F ≤ exceptionalIncidences := by
  let q := Fintype.card F
  have hh : (8 * ((m + 1) * (d + 1))) * (d + 1) < 3200 * (d + 1) := by
    calc
      _ = 8 * (m + 1) * (d + 1) ^ 2 := by ring
      _ ≤ q := hlow
      _ < _ := hhigh
  have hs : 8 * ((m + 1) * (d + 1)) < 3200 := by
    exact Nat.lt_of_not_ge fun he => (Nat.not_le_of_gt hh) (Nat.mul_le_mul_right (d + 1) he)
  have hm' : m + 1 ≤ (m + 1) * (d + 1) := by simp
  have hd' : d + 1 ≤ (m + 1) * (d + 1) := by simp
  have hm : m ≤ 400 := by omega
  have hhigh' : q < 3200 * (d + 1) := hhigh
  have hq : q ≤ 1280000 := by omega
  have hN : (EndToEnd.lines (F := F) (m := m)).card ≤ q ^ m * q ^ m := by
    unfold EndToEnd.lines
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    simp [q]
  have hpow : q ^ m ≤ 1280000 ^ 400 := by
    calc
      q ^ m ≤ 1280000 ^ m := Nat.pow_le_pow_left hq _
      _ ≤ 1280000 ^ 400 := Nat.pow_le_pow_right (by omega) hm
  unfold exceptionalIncidences
  exact Nat.mul_le_mul (hN.trans (Nat.mul_le_mul hpow hpow)) hq

/-- Positive uniform incidence loss has an absolute lower bound in the
finite exceptional range. At zero loss the imported interpolation theorem
applies exactly, without discarding any words or enlarging the degree. -/
theorem exceptional_classical (hm : 1 ≤ m)
    (hlow : 8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F)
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
      8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F) :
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
      8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F)
    (A : Finset X → POVM W D) (B : X → POVM F D)
    (hLegal : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g → (A S).effect g = 0) :
    Bounds (d := d) A B (6 * sharpBlockConstant exceptionalIncidences)
      (MixedBlock.loss ρ μ A B) := by
  have hhalf : 2 * d + 1 ≤ Fintype.card F :=
    hq.elim (fun h => by omega) quadratic_implies_half
  have hR : (1 : ℝ) ≤ exceptionalIncidences := by
    exact_mod_cast (show 1 ≤ exceptionalIncidences from exceptionalIncidences_pos)
  apply of_threeBounds A B
  · exact mul_nonneg (by unfold sharpBlockConstant; positivity) (line_loss_nonneg hm A B)
  · exact sharp_line_with_R hm hhalf _ hR (classical_either hm hq)
      maxDensity_psd maxDensity_trace A B hLegal

section Parameters

variable {U : Type} [Fintype U]

local notation "Line" => LocalVerifierSampler.Line F m

/-- The hidden-point comparison in the exact uniform line/parameter
experiment. Output labels are interpreted as actual polynomials. -/
def paramPointError (A : Line → POVM U D)
    (p : Line → U → Polynomial F) (Q : POVM W D) : ℝ :=
  𝔼 l : Line, 𝔼 t : F, prob ρ (A l) Q (fun u w =>
    (p l u).eval t ≠
      MvPolynomial.eval (LocalVerifierSampler.point l t) (CVY.cvyWordPolynomial d w))

theorem paramPointError_eq (hm : 0 < m) (A : Line → POVM U D)
    (p : Line → U → Polynomial F) (Q : POVM W D)
    (hQ : ∀ w ∉ C, Q.effect w = 0) :
    linePointError (CVY.bitLinePOVM hm A p) Q = paramPointError (d := d) A p Q := by
  classical
  let B (x : X) : POVM F D := mapOutcome (fun w : W => w x) Q
  have hB : linePointError (CVY.bitLinePOVM hm A p) Q =
      MixedBlock.loss ρ μ (CVY.bitLinePOVM hm A p) B := by
    unfold linePointError MixedBlock.loss
    apply sum_congr rfl
    intro j _
    congr 1
    have h := prob_map maxDensity_psd (CVY.bitLinePOVM hm A p j.1) Q id
      (fun w : W => w j.2) (fun (g : W) a => g j.2 ≠ a)
    simpa only [B, mapOutcome_id, id_eq] using h.symm
  rw [hB, CVY.bitParamLineLoss_eq maxDensity_psd hm A p B]
  unfold CVY.bitParamLineLoss paramPointError
  apply expect_congr rfl
  intro l _
  apply expect_congr rfl
  intro t _
  let x := LocalVerifierSampler.point l t
  have h := prob_map maxDensity_psd (A l) Q id (fun w : W => w x)
    (fun (u : U) a => (p l u).eval t ≠ a)
  have hread : prob ρ (A l) (B x) (fun u a => (p l u).eval t ≠ a) =
      prob ρ (A l) Q (fun u w => (p l u).eval t ≠ w x) := by
    simpa only [B, mapOutcome_id, id_eq] using h
  rw [hread]
  apply CVY.cvy_prob_congr_supported
  intro u w _ hw
  have hmem : w ∈ C := by by_contra hn; exact hw (hQ w hn)
  rw [CVY.cvyWordPolynomial_eval hmem]

/-- Literal form of Halting-LCS Theorem `thm:trace`: arbitrary POVMs of legal
univariate answers at uniform lines and the uniform hidden point. The
decoder is a projective measurement with polynomial readout on the
unchanged local space; its physical transpose gives Alice's decoder. -/
theorem polynomial_decoder [Nonempty D] (hm : 0 < m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨
      8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F)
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
      paramPointError (d := d) A p Q ≤ K * δ ∧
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
  · rwa [← paramPointError_eq hm A p Q hQs]
  · rw [← CVY.cvyWholeLineExpectation maxDensity_psd hm hd A p hp Q hQs]
    exact h3

end Parameters

end Line

end Papers.LowTotalDegree.BCSHalting.HaltingLCSTracialLine
