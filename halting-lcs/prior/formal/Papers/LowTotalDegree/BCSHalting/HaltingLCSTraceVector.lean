module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSTracialLine
public import Papers.LowTotalDegree.Stability
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! The predictable-vector lemma of Halting-LCS §2 follows from the independently
verified tracial decoder. This is an alternative to the manuscript's minimax proof:
first average the actual line effects conditional on the point, then find a unit
vector in the range of one decoded projector by a normalized trace comparison. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSTraceVector

open Matrix Finset Cslib.Quantum StrategyMatrix FilterIteration
open CVYBase (maxDensity maxDensity_psd maxDensity_pairTrace)
open CVYBase (normTrace normTrace_apply normTrace_one)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder Kronecker

section Probability

variable {D A B : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype A] [Fintype B]

local notation "ρ" => (maxDensity D)

/-- The agreement part of the original two-outcome experiment, in normalized
trace form after transposing the physical Alice effects. -/
theorem prob_ne_eq (L : POVM A D) (N : POVM B D) (read : B → A) :
    prob ρ (transposePOVM L) N (fun a b => a ≠ read b) =
      1 - ∑ b, normTrace (L.effect (read b) * N.effect b) := by
  classical
  simp only [prob, transposePOVM, maxDensity_pairTrace]
  rw [Finset.sum_comm]
  let p (a : A) (b : B) := normTrace (L.effect a * N.effect b)
  have hmass : (∑ b, ∑ a, p a b) = 1 := by
    simp only [p, ← map_sum, ← Matrix.sum_mul, L.sum_effect, Matrix.one_mul, N.sum_effect,
      normTrace_one]
  calc
    _ = ∑ b, ∑ a, (p a b - (if a = read b then p a b else 0)) := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      by_cases h : a = read b <;> simp [h, p]
    _ = _ := by
      simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, hmass]
      rfl

end Probability

section Conditional

variable {F D V : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype V] {m d : ℕ}

local notation "X" => (Fin m → F)
local notation "W" => (X → F)
local notation "M" => Matrix D D ℂ
local notation "ρ" => (maxDensity D)
local notation "μ" => (EndToEnd.lineLaw (F := F) (m := m))
local notation "C" => (EndToEnd.code F m d)
local notation "nX" => (Fintype.card X : ℝ)

/-- The actual conditional point measurement of §2: group each tracial line effect
by its evaluation and average it given x under uniform line incidence. -/
def conditionalPoint (hm : 1 ≤ m) (A : Finset X → POVM W D) (x : X) : POVM F D where
  effect a := nX • ∑ S, queryWeight μ (S, x) •
    (mapOutcome (fun w : W => w x) (A S)).effect a
  posSemidef a := (posSemidef_sum _ fun S _ =>
    ((mapOutcome (fun w : W => w x) (A S)).posSemidef a).smul
      (query_nonneg (EndToEnd.lineLaw_isPairLaw hm) (S, x))).smul (by positivity : 0 ≤ nX)
  sum_effect := by
    classical
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [← Finset.smul_sum, POVM.sum_effect, ← Finset.sum_smul]
    rw [show (∑ S, queryWeight μ (S, x)) = 1 / nX from
      (EndToEnd.lineLaw_isPairLaw hm).marginal_eq x, smul_smul,
      mul_one_div_cancel (by positivity : nX ≠ 0), one_smul]

omit [Nonempty D] in
theorem conditionalPoint_effect (hm : 1 ≤ m) (A : Finset X → POVM W D) (x : X) (a : F) :
    (conditionalPoint hm A x).effect a =
      nX • ∑ S, queryWeight μ (S, x) • (mapOutcome (fun w : W => w x) (A S)).effect a := rfl

omit [Nonempty D] in
/-- Averaging any linear matched-event trace under conditional point effects
is exactly averaging the original legal line effects under uniform incidences. -/
theorem average_match_eq (hm : 1 ≤ m) (A : Finset X → POVM W D)
    (N : X → V → M) (r : X → V → F) :
    (∑ x, (∑ b, normTrace ((conditionalPoint hm A x).effect (r x b) * N x b)) / nX) =
      ∑ j : Finset X × X, queryWeight μ j *
        ∑ b, normTrace ((mapOutcome (fun w : W => w j.2) (A j.1)).effect
          (r j.2 b) * N j.2 b) := by
  classical
  have hn : nX ≠ 0 := by positivity
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [conditionalPoint_effect, Matrix.smul_mul, Matrix.sum_mul, map_smul, smul_eq_mul,
    map_sum]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hn]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun S _ => (mul_sum _ _ _).symm

/-- The point-averaged mismatch against an arbitrary readout on Bob's original
space, after averaging Alice's effects first or reading the sampled line first. -/
theorem incidence_loss_eq (hm : 1 ≤ m) (A : Finset X → POVM W D)
    (B : X → POVM V D) (r : X → V → F) :
    (∑ j : Finset X × X, queryWeight μ j *
        prob ρ (transposePOVM (A j.1)) (B j.2) (fun g b => g j.2 ≠ r j.2 b)) =
      1 - ∑ x, (∑ b, normTrace ((conditionalPoint hm A x).effect (r x b) *
        (B x).effect b)) / nX := by
  classical
  let E (j : Finset X × X) := ∑ b, normTrace
    ((mapOutcome (fun w : W => w j.2) (A j.1)).effect (r j.2 b) * (B j.2).effect b)
  have h (j : Finset X × X) :
      prob ρ (transposePOVM (A j.1)) (B j.2) (fun g b => g j.2 ≠ r j.2 b) = 1 - E j := by
    have hmap := RecoveryDistance.prob_map maxDensity_psd (transposePOVM (A j.1)) (B j.2)
      (fun w : W => w j.2) id (fun a (b : V) => a ≠ r j.2 b)
    simp only [mapOutcome_id, id_eq, mapOutcome_transpose, prob_ne_eq] at hmap
    exact hmap.symm
  simp only [h, mul_sub, mul_one, sum_sub_distrib,
    query_sum (EndToEnd.lineLaw_isPairLaw hm)]
  rw [average_match_eq hm A (fun x => (B x).effect) r]

/-- The averaged nonprojectivity e in the manuscript. -/
def pointDefect (hm : 1 ≤ m) (A : Finset X → POVM W D) : ℝ :=
  ∑ x, (1 - ∑ a, normTrace
    ((conditionalPoint hm A x).effect a * (conditionalPoint hm A x).effect a)) / nX

/-- The normalized-trace form d₀ of the manuscript. -/
def quadraticDefect (hm : 1 ≤ m) (A : Finset X → POVM W D) (T : M) : ℝ :=
  normTrace (Tᴴ * T) - ∑ x, (∑ a, normTrace
    (Tᴴ * (conditionalPoint hm A x).effect a * T * (conditionalPoint hm A x).effect a)) / nX

/-- The manuscript's d₀(I) is exactly the averaged nonprojectivity. -/
theorem quadraticDefect_one (hm : 1 ≤ m) (A : Finset X → POVM W D) :
    quadraticDefect hm A 1 = pointDefect hm A := by
  have hn : nX ≠ 0 := by positivity
  simp only [quadraticDefect, pointDefect, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    normTrace_one, sub_div, Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    mul_div_cancel₀ _ hn]

/-- The original line test with the conditional point measurement as Bob's
strategy has rejection exactly e, with no factor lost. -/
theorem conditional_loss_eq (hm : 1 ≤ m) (A : Finset X → POVM W D) :
    MixedBlock.loss ρ μ (fun S => transposePOVM (A S)) (conditionalPoint hm A) =
      pointDefect hm A := by
  classical
  unfold MixedBlock.loss pointDefect
  have h := incidence_loss_eq hm A (conditionalPoint hm A) (fun _ => id)
  simp only [id_eq] at h
  rw [h]
  have hn : nX ≠ 0 := by positivity
  simp only [sub_div, Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    mul_div_cancel₀ _ hn]

local notation "H" => EuclideanSpace ℂ D

/-- Hermitian score operator of a fixed global prediction word. -/
def scoreOp (L : X → POVM F D) (f : W) : M :=
  nX⁻¹ • ∑ x, (L x).effect (f x)

omit [Field F] [DecidableEq F] [Nonempty D] in
theorem scoreOp_isHermitian (L : X → POVM F D) (f : W) : (scoreOp L f).IsHermitian :=
  ((posSemidef_sum _ fun x _ => (L x).posSemidef (f x)).smul
    (by positivity : 0 ≤ nX⁻¹)).isHermitian

omit [Field F] [Nonempty D] in
/-- Exact average success of a quantum word readout against point effects. -/
theorem score_average (L : X → POVM F D) (Q : POVM W D) :
    (∑ f, normTrace (scoreOp L f * Q.effect f)) =
      ∑ x, (∑ f, normTrace ((L x).effect (f x) * Q.effect f)) / nX := by
  classical
  simp only [scoreOp, Matrix.smul_mul, Matrix.sum_mul, map_sum, map_smul, smul_eq_mul,
    ← Finset.mul_sum, div_eq_inv_mul]
  rw [Finset.sum_comm]

/-- Real quadratic form of a matrix in the original local Hilbert space. -/
def qform (T : M) (u : H) : ℝ := (star u.ofLp ⬝ᵥ (T *ᵥ u.ofLp)).re

omit [DecidableEq D] [Nonempty D] in
/-- The coordinate formula really is the expected Hilbert-space inner product. -/
theorem qform_eq_inner (T : M) (u : H) :
    qform T u = (inner ℂ u (WithLp.toLp 2 (T *ᵥ u.ofLp) : H)).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, qform, dotProduct_comm]

omit [DecidableEq D] [Nonempty D] in
theorem qform_sub (T R : M) (u : H) : qform (T - R) u = qform T u - qform R u := by
  simp only [qform, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

omit [DecidableEq D] [Nonempty D] in
theorem qform_scale_matrix (t : ℝ) (T : M) (u : H) : qform (t • T) u = t * qform T u := by
  simp only [qform, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

omit [DecidableEq D] [Nonempty D] in
theorem qform_scale_vector (t : ℝ) (T : M) (u : H) :
    qform T (t • u) = t ^ 2 * qform T u := by
  change (star (t • u.ofLp) ⬝ᵥ (T *ᵥ (t • u.ofLp))).re = _
  simp only [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.real_smul, Complex.re_ofReal_mul, qform]
  ring

omit [Nonempty D] in
theorem qform_one (u : H) : qform (1 : M) u = ‖u‖ ^ 2 := by
  rw [qform, Matrix.one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

omit [Field F] [DecidableEq F] [Nonempty D] in
theorem qform_scoreOp (L : X → POVM F D) (f : W) (u : H) :
    qform (scoreOp L f) u = ∑ x, qform ((L x).effect (f x)) u / nX := by
  rw [scoreOp, qform_scale_matrix]
  simp only [qform, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, ← Finset.mul_sum,
    div_eq_inv_mul]

omit [Field F] in
/-- A high trace-weighted score yields a unit vector in a single supported
projector range attaining the desired score threshold. No lower bound on that
projector's normalized rank is needed. -/
theorem extract_in_projector (L : X → POVM F D) (Q : POVM W D)
    (hQ : EndToEnd.IsProjPOVM Q) (β : ℝ)
    (hscore : 1 - β < ∑ f, normTrace (scoreOp L f * Q.effect f)) :
    ∃ f : W, Q.effect f ≠ 0 ∧ ∃ u : H, ‖u‖ = 1 ∧ Q.effect f *ᵥ u.ofLp = u.ofLp ∧
      1 - qform (scoreOp L f) u < β := by
  classical
  let R (f : W) : M := (1 - β) • (1 : M) - scoreOp L f
  have htrace : (∑ f, normTrace (R f * Q.effect f)) < 0 := by
    have he : (∑ f, normTrace (R f * Q.effect f)) =
        (1 - β) - ∑ f, normTrace (scoreOp L f * Q.effect f) := by
      simp only [R, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, map_sub, map_smul,
        smul_eq_mul, sum_sub_distrib, ← Finset.mul_sum, ← map_sum, Q.sum_effect,
        normTrace_one, mul_one]
    rw [he]
    exact sub_neg.mpr hscore
  obtain ⟨f, hf⟩ : ∃ f : W, normTrace (R f * Q.effect f) < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (sum_nonneg fun f _ => hn f)) htrace
  let T := Q.effect f
  have hT : T * T = T := hQ f
  have hTH : Tᴴ = T := (Q.posSemidef f).isHermitian.eq
  have hTnz : T ≠ 0 := by
    intro h0
    change normTrace (R f * T) < 0 at hf
    rw [h0, Matrix.mul_zero, map_zero] at hf
    exact (lt_irrefl _ hf)
  have hR : (R f).IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 - β : ℝ))).sub (scoreOp_isHermitian L f)
  have hB : (Tᴴ * R f * T).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ hR
  have hBtrace : normTrace (Tᴴ * R f * T) < 0 := by
    rw [normTrace_apply] at hf ⊢
    rw [hTH, Matrix.mul_assoc, Matrix.trace_mul_comm T, Matrix.mul_assoc, hT]
    exact hf
  obtain ⟨z, hz⟩ : ∃ z : D → ℂ, (star z ⬝ᵥ ((Tᴴ * R f * T) *ᵥ z)).re < 0 := by
    by_contra! hn
    have hp := ChoiMap.psd_of_re_nonneg hB hn
    have hp' : 0 ≤ normTrace (Tᴴ * R f * T) := by
      rw [normTrace_apply]
      exact div_nonneg (Complex.nonneg_iff.mp hp.trace_nonneg).1 (by positivity)
    exact (not_lt_of_ge hp') hBtrace
  let v : H := WithLp.toLp 2 (T *ᵥ z)
  have hv : qform (R f) v < 0 := by
    change (star (T *ᵥ z) ⬝ᵥ (R f *ᵥ (T *ᵥ z))).re < 0
    simpa only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.vecMul_vecMul] using hz
  have hv₀ : v ≠ 0 := by
    intro he
    simp [he, qform] at hv
  let u : H := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv₀
  refine ⟨f, hTnz, u, hu, ?_, ?_⟩
  · change T *ᵥ (‖v‖⁻¹ • (T *ᵥ z)) = ‖v‖⁻¹ • (T *ᵥ z)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hT]
  · have huneg : qform (R f) u < 0 := by
      change qform (R f) (‖v‖⁻¹ • v) < 0
      rw [qform_scale_vector]
      exact mul_neg_of_pos_of_neg (by positivity : 0 < (‖v‖⁻¹ : ℝ) ^ 2) hv
    simp only [R, qform_sub, qform_scale_matrix, qform_one, hu, one_pow, mul_one] at huneg
    linarith only [huneg]

/-- The maximum single-symbol probability, taken over the entire field. -/
def maxProb (L : POVM F D) (u : H) : ℝ :=
  univ.sup' univ_nonempty (fun a => qform (L.effect a) u)

omit [DecidableEq F] [Nonempty D] in
theorem le_maxProb (L : POVM F D) (u : H) (a : F) : qform (L.effect a) u ≤ maxProb L u :=
  by
    unfold maxProb
    exact Finset.le_sup' (fun a => qform (L.effect a) u) (mem_univ a)

/-- The same threshold works for every field, degree, point dimension and
original Hilbert-space dimension. -/
def threshold (β : ℝ) : ℝ :=
  β / (6 * sharpBlockConstant HaltingLCSTracialLine.exceptionalIncidences)

theorem threshold_pos {β : ℝ} (hβ : 0 < β) : 0 < threshold β := by
  unfold threshold sharpBlockConstant
  positivity

/-- Strong form: the unit vector has mean prediction error below β for one
actual degree-bounded polynomial, even without maximizing point by point. -/
theorem predictable_polynomial (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨ 8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F)
    (A : Finset X → POVM W D)
    (hLegal : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g → (A S).effect g = 0)
    {β : ℝ} (he : pointDefect hm A < threshold β) :
    ∃ f ∈ C, ∃ u : H, ‖u‖ = 1 ∧
      1 - ∑ x, qform ((conditionalPoint hm A x).effect (f x)) u / nX < β := by
  classical
  have hlegal' : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g →
      (transposePOVM (A S)).effect g = 0 := by
    intro S hS g hg
    change ((A S).effect g)ᵀ = 0
    rw [hLegal S hS g hg, transpose_zero]
  have hdecode := HaltingLCSTracialLine.either hm hq
    (fun S => transposePOVM (A S)) (conditionalPoint hm A) hlegal'
  rw [conditional_loss_eq] at hdecode
  obtain ⟨Q, hQ, hQc, _, _, _, _, hpoint, _⟩ := hdecode
  have hpoint' := incidence_loss_eq hm A (fun _ => Q) (fun x w => w x)
  change HaltingLCSTracialLine.linePointError (fun S => transposePOVM (A S)) Q = _ at hpoint'
  rw [hpoint', ← score_average] at hpoint
  let K := 6 * sharpBlockConstant HaltingLCSTracialLine.exceptionalIncidences
  have hK : 0 < K := by unfold K sharpBlockConstant; positivity
  have he' : K * pointDefect hm A < β := by
    change pointDefect hm A < β / K at he
    simpa only [mul_comm] using (lt_div_iff₀ hK).mp he
  have hs : 1 - β < ∑ f, normTrace (scoreOp (conditionalPoint hm A) f * Q.effect f) := by
    have hh := hpoint.trans_lt he'
    linarith only [hh]
  obtain ⟨f, hf, u, hu, _, hscore⟩ := extract_in_projector (conditionalPoint hm A) Q hQ β hs
  have hf' : f ∈ C := by by_contra hn; exact hf (hQc f hn)
  exact ⟨f, hf', u, hu, by rwa [qform_scoreOp] at hscore⟩

/-- Halting-LCS lemma lem:trace-vector, with the exact pointwise maximum and
uniform point average. The proof does not depend on the lemma's own
manuscript proof: its input is the independently derived tracial decoder. -/
theorem predictable_vector (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨ 8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F)
    (A : Finset X → POVM W D)
    (hLegal : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g → (A S).effect g = 0)
    {β : ℝ} (he : pointDefect hm A < threshold β) :
    ∃ u : H, ‖u‖ = 1 ∧ 1 - ∑ x, maxProb (conditionalPoint hm A x) u / nX < β := by
  classical
  obtain ⟨f, _, u, hu, h⟩ := predictable_polynomial hm hq A hLegal he
  refine ⟨u, hu, lt_of_le_of_lt ?_ h⟩
  apply sub_le_sub_left
  exact sum_le_sum fun x _ => div_le_div_of_nonneg_right (le_maxProb _ _ (f x)) (by positivity)

/-- The same lemma with actual finite univariate reply labels and their
legal degree-bounded polynomial interpretation. -/
theorem predictable_vector_parameterized {U : Type} [Fintype U] (hm : 0 < m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨ 8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F)
    (A : LocalVerifierSampler.Line F m → POVM U D)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F)
    (hp : ∀ l u, (p l u).natDegree ≤ d) {β : ℝ}
    (he : quadraticDefect hm (CVY.bitLinePOVM hm A p) 1 < threshold β) :
    ∃ u : H, ‖u‖ = 1 ∧
      1 - ∑ x, maxProb (conditionalPoint hm (CVY.bitLinePOVM hm A p) x) u / nX < β := by
  rw [quadraticDefect_one] at he
  exact predictable_vector hm hq (CVY.bitLinePOVM hm A p) (CVY.bitLinePOVM_legal hm A p hp) he

end Conditional

end Papers.LowTotalDegree.BCSHalting.HaltingLCSTraceVector
