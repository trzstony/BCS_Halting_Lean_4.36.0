module

public import Papers.LowTotalDegree.BCSHalting.RecoveryAffineDecoder
public import Papers.LowTotalDegree.OneBitAnswers
public import Papers.LowTotalDegree.FriedlSudanAbsolute
import Mathlib.Tactic

/-! Use the one-bit line theorem on the actual nonzero trace test. The
missing zero trace answer is a deterministic false bit and has no loss. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryNonzeroTrace

open Matrix Finset Cslib.Quantum StrategyMatrix
open RecoveryReadout RecoveryDistance RecoveryComparison
open RecoveryAffineDecoder RecoveryMaskMarginals
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "Point" => Fin n → F

omit [Fintype F] [DecidableEq F] in
private theorem trace_signed (r a : F) :
    TracialSignDecoding.signed (traceBit r a) = -TraceCharacter.sign r a := by
  rw [TraceCharacter.sign, traceBit, TracialSignDecoding.signed, TraceCharacter.bitSign]
  by_cases h : Algebra.trace (ZMod 2) F (r * a) = 0 <;> simp [h]

omit [Fintype F] [DecidableEq F] in
private theorem add_eq_zero_iff (a b : F) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a + (b + b) := by rw [add_self_zero, add_zero]
      _ = b := by rw [← add_assoc, h, zero_add]
  · rintro rfl
    exact add_self_zero a

/-- The full trace-sign family meets precisely the orthogonality condition
of the one-bit theorem, including its zero row. -/
theorem full_sign_law : OneBitAnswers.SignLaw (T := F) uWeight traceBit where
  nonneg := uWeight_nonneg
  sum_one := uWeight_normalized
  orthogonal a b := by
    have h (r : F) :
        TracialSignDecoding.signed (traceBit r a) * TracialSignDecoding.signed (traceBit r b) =
          TraceCharacter.sign (a + b) r := by
      rw [trace_signed, trace_signed, neg_mul_neg, TraceCharacter.sign, TraceCharacter.sign,
        TraceCharacter.sign, mul_comm r a, mul_comm r b, add_mul, map_add,
        TraceCharacter.bitSign_add]
    simp only [h, uWeight, ← mul_sum, TraceCharacter.sum_sign, add_eq_zero_iff]
    by_cases hₐ : a = b
    · simp only [hₐ, ite_true]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · simp only [hₐ, ite_false, mul_zero]

/-- A virtual answer at r=0; all nonzero queries use precisely the
original bit measurement. -/
noncomputable def extendBob (M : Point → TraceIndex F → POVM Bool κ) (p : Point) (r : F) :
    POVM Bool κ :=
  if hr : r = 0 then mapOutcome (fun _ => false) (M p ⟨1, one_ne_zero⟩) else M p ⟨r, hr⟩

omit [Fintype F] [Algebra (ZMod 2) F] in
theorem extendBob_nonzero (M : Point → TraceIndex F → POVM Bool κ) (p : Point)
    (r : TraceIndex F) : extendBob M p r.val = M p r := by
  simp only [extendBob, dite_eq_right r.property]

theorem extendBob_zero_event {ρ : Density} (hρ : ρ.PosSemidef)
    (L : POVM (Word F n) ι) (M : Point → TraceIndex F → POVM Bool κ) (p : Point) :
    disagree ρ L (extendBob M p 0) (fun w => traceBit 0 (w p)) id = 0 := by
  rw [disagree, extendBob, dite_eq_left rfl, ← mapOutcome_id L, prob_map hρ]
  unfold prob
  simp only [id_eq, traceBit, zero_mul, map_zero, ne_eq, not_true_eq_false,
    decide_false, ite_false, sum_const_zero]

/-- Omitting zero multiplies an all-trace average by the reciprocal of this rate. -/
noncomputable def rate (F : Type) [Field F] [Fintype F] [DecidableEq F] : ℝ :=
  (Fintype.card (TraceIndex F) : ℝ) / Fintype.card F

omit [Algebra (ZMod 2) F] in
theorem rate_pos : 0 < rate F := by
  let : Nonempty (TraceIndex F) := ⟨⟨1, one_ne_zero⟩⟩
  exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

omit [Algebra (ZMod 2) F] in
theorem rate_le_one : rate F ≤ 1 := by
  have h := Fintype.card_le_of_injective (α := TraceIndex F) Subtype.val Subtype.val_injective
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [one_mul]
  exact_mod_cast h

omit [Algebra (ZMod 2) F] in
theorem expect_nonzero (f : F → ℝ) (h : f 0 = 0) :
    (𝔼 r : F, f r) = rate F * (𝔼 r : TraceIndex F, f r.val) := by
  let : Nonempty (TraceIndex F) := ⟨⟨1, one_ne_zero⟩⟩
  rw [expect_eq_inv_sum, expect_eq_inv_sum, Fintype.sum_eq_add_sum_subtype_ne f 0, h, zero_add]
  unfold rate
  have hN : (Fintype.card (TraceIndex F) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem extendBob_avg {ρ : Density} (hρ : ρ.PosSemidef)
    (L : POVM (Word F n) ι) (M : Point → TraceIndex F → POVM Bool κ) (p : Point) :
    avg uWeight (fun r => disagree ρ L (extendBob M p r) (fun w => traceBit r (w p)) id) =
      rate F * avg uWeight (fun (r : TraceIndex F) =>
        disagree ρ L (M p r) (fun w => traceBit r.val (w p)) id) := by
  simp only [avg_eq_expect]
  rw [expect_nonzero _ (extendBob_zero_event hρ L M p)]
  simp only [extendBob_nonzero]

/-- The loss using exactly the paper's actual trace queries on the
intermediate affine-line answer measurements. -/
noncomputable def lineLoss (ρ : Density) (A : Finset Point → POVM (Word F n) ι)
    (M : Point → TraceIndex F → POVM Bool κ) : ℝ :=
  OneBitAnswers.bitLoss ρ EndToEnd.lineLaw uWeight (fun r a => traceBit r.val a) A M

theorem lineLoss_extend {ρ : Density} (hρ : ρ.PosSemidef)
    (A : Finset Point → POVM (Word F n) ι) (M : Point → TraceIndex F → POVM Bool κ) :
    OneBitAnswers.bitLoss ρ EndToEnd.lineLaw uWeight traceBit A (extendBob M) =
      rate F * lineLoss ρ A M := by
  change (∑ j : Finset Point × Point, FilterIteration.queryWeight EndToEnd.lineLaw j *
    avg uWeight (fun r => disagree ρ (A j.1) (extendBob M j.2 r)
      (fun w => traceBit r (w j.2)) id)) =
      rate F * (∑ j : Finset Point × Point, FilterIteration.queryWeight EndToEnd.lineLaw j *
        avg uWeight (fun r : TraceIndex F =>
          disagree ρ (A j.1) (M j.2 r) (fun w => traceBit r.val (w j.2)) id))
  simp only [extendBob_avg hρ, mul_left_comm _ (rate F), ← mul_sum]

theorem word_prediction_extend {ρ : Density} (hρ : ρ.PosSemidef)
    (P : POVM (Word F n) ι) (M : Point → TraceIndex F → POVM Bool κ) :
    OneBitAnswers.pointBitLoss ρ uWeight traceBit P (extendBob M) =
      rate F * (𝔼 r : TraceIndex F, 𝔼 p : Point,
        disagree ρ P (M p r) (fun w => traceBit r.val (w p)) id) := by
  change (∑ p : Point, avg uWeight (fun r => disagree ρ P (extendBob M p r)
    (fun w => traceBit r (w p)) id) / Fintype.card Point) = _
  simp only [extendBob_avg hρ, mul_div_assoc, ← mul_sum, avg_eq_expect]
  rw [← expect_comm (fun p : Point => fun r : TraceIndex F =>
    disagree ρ P (M p r) (fun w => traceBit r.val (w p)) id)]
  congr 1
  rw [expect_eq_inv_sum, ← sum_div, div_eq_mul_inv, mul_comm]

theorem lineLoss_nonneg {ρ : Density} (hρ : ρ.PosSemidef) (hn : 1 ≤ n)
    (A : Finset Point → POVM (Word F n) ι) (M : Point → TraceIndex F → POVM Bool κ) :
    0 ≤ lineLoss ρ A M := by
  unfold lineLoss OneBitAnswers.bitLoss
  exact sum_nonneg fun j _ => mul_nonneg
    (FilterIteration.query_nonneg (EndToEnd.lineLaw_isPairLaw hn) j)
    (sum_nonneg fun r _ => mul_nonneg (uWeight_nonneg r) (prob_nonneg hρ _ _ _))

/-- Corollary 5.3 in the actual nonzero-trace experiment, without paying an
extra constant. The factor cancelling the dummy trace row is exact. -/
theorem wordLocal_of_lineLoss {ρ : Density} (hρ : ρ.PosSemidef) (hρ₁ : ρ.trace = 1)
    (hn : 1 ≤ n) (hq : 3 ≤ Fintype.card F) (R : ℝ) (hR : 1 ≤ R)
    (hcl : EndToEnd.Classical (EndToEnd.code F n 1) EndToEnd.lineLaw R)
    (A : Finset Point → POVM (Word F n) ι) (M : Point → TraceIndex F → POVM Bool κ)
    (hLegal : ∀ B, EndToEnd.lineLaw B ≠ 0 →
      ∀ g, ¬EndToEnd.Legal (EndToEnd.code F n 1) B g → (A B).effect g = 0)
    {δ : ℝ} (hδ : lineLoss ρ A M ≤ δ) :
    Nonempty (WordLocal ρ M ((12 * EndToEnd.blockConstant R + 9) * δ)) := by
  have hk : 0 ≤ 12 * EndToEnd.blockConstant R + 9 := by
    unfold EndToEnd.blockConstant EndToEnd.boostConstant Tensor.K1
    positivity [EndToEnd.accuracyRadius_pos hR]
  have hδ₀ : 0 ≤ δ := (lineLoss_nonneg hρ hn A M).trans hδ
  obtain ⟨P, Q, hP, hQ, hp, hq', hpred, hagree, _⟩ :=
    OneBitAnswers.line_soundness hρ hρ₁ F n 1 hn hq R hR hcl A (extendBob M) hLegal
      (full_sign_law (F := F))
  rw [lineLoss_extend hρ A M] at hpred hagree
  rw [word_prediction_extend hρ P M] at hpred
  have hp' : rate F * (𝔼 r : TraceIndex F, 𝔼 p : Point,
      disagree ρ P (M p r) (fun w => traceBit r.val (w p)) id) ≤
      rate F * ((12 * EndToEnd.blockConstant R + 9) * δ) := by
    rw [mul_left_comm]
    exact hpred.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hδ (rate_pos (F := F)).le) hk)
  have ha' : prob ρ P Q (· ≠ ·) ≤ (12 * EndToEnd.blockConstant R + 9) * δ := by
    apply hagree.trans
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hδ (rate_pos (F := F)).le).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (rate_le_one (F := F)) hδ₀)) hk
  exact ⟨⟨P, Q, hP, hQ, hp, hq', ha', (mul_le_mul_iff_of_pos_left rate_pos).mp hp'⟩⟩

end Papers.LowTotalDegree.BCSHalting.RecoveryNonzeroTrace
