module

public import Papers.LowTotalDegree.BCSHalting.RecoveryLineConditioning
import Mathlib.Tactic

/-! From punctured-word intercept/slope measurements at each line, obtain
the legal affine-line POVM used by the nonzero-trace one-bit theorem. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryLineAdapter

open Matrix Finset Cslib.Quantum StrategyMatrix
open LocalVerifierSampler RecoveryLineExtension RecoveryLineConditioning
open RecoveryComparison RecoveryDistance RecoveryReadout RecoveryMaskMarginals
open RecoveryAffineDecoder (Word)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "Point" => Fin n → F
local notation "NZ" => ThreeVariableVerifierCore.TraceIndex F

/-- Alice's affine-line answer is the grouped intercept/slope measurement.
Off the line support any single fallback POVM suffices. -/
noncomputable def affineLinePOVM (hn : 0 < n) (A : Line F n → POVM (F × F) ι) :
    Finset Point → POVM (Word F n) ι := fun S =>
  if h : S ∈ EndToEnd.lines then mapOutcome (fun a => extendLine ⟨S, h⟩ a.1 a.2) (A ⟨S, h⟩)
  else mapOutcome (fun _ => 0) (A (Classical.choice (line_nonempty hn)))

omit [Algebra (ZMod 2) F] in
theorem affineLinePOVM_on (hn : 0 < n) (A : Line F n → POVM (F × F) ι) (l : Line F n) :
    affineLinePOVM hn A l.val = mapOutcome (fun a => extendLine l a.1 a.2) (A l) := by
  simp only [affineLinePOVM, dite_eq_left l.property]

omit [Algebra (ZMod 2) F] in
theorem affineLinePOVM_legal (hn : 0 < n) (A : Line F n → POVM (F × F) ι) :
    ∀ B, EndToEnd.lineLaw B ≠ 0 →
      ∀ g, ¬ EndToEnd.Legal (EndToEnd.code F n 1) B g →
        (affineLinePOVM hn A B).effect g = 0 := by
  intro B hB g hg
  have hb : B ∈ EndToEnd.lines := by
    by_contra h
    simp only [EndToEnd.lineLaw, ite_eq_right h, ne_self_iff_false] at hB
  rw [affineLinePOVM, dite_eq_left hb]
  apply mapOutcome_effect_zero
  intro a h
  apply hg
  subst g
  exact ⟨_, extendLine_code ⟨B, hb⟩ a.1 a.2, fun _ _ => rfl⟩

/-- Error of a decoded intercept/slope pair against the original indexed
bit POVM, including the slope-only entries. -/
noncomputable def puncturedLoss (ρ : Density) (A : POVM (F × F) ι)
    (B : Index F → POVM Bool κ) : ℝ :=
  𝔼 i : Index F,
    disagree ρ A (B i) (fun a => traceBit 1 (i.val.1 * a.1 + i.val.2 * a.2)) id

omit [Fintype F] [DecidableEq F] in
theorem line_trace_eq (r : NZ) (z u v : F) :
    traceBit r.val (u + z * v) =
      traceBit 1 ((pointIndex r z).val.1 * u + (pointIndex r z).val.2 * v) := by
  simp only [traceBit, pointIndex, one_mul]
  rw [mul_add, mul_assoc]

/-- In Section 9.3's Step 2, the comparison against a fixed trace at a
fixed point is the actual punctured bit comparison for the point entry. -/
theorem pointLoss_eq {ρ : Density} (hρ : ρ.PosSemidef) (hn : 0 < n)
    (A : Line F n → POVM (F × F) ι)
    (M : Point → NZ → POVM Bool κ)
    (B : Line F n → Index F → POVM Bool κ)
    (hB : ∀ l r z, B l (pointIndex r z) = M (point l z) r)
    (l : Line F n) (r : NZ) (z : F) :
    disagree ρ (affineLinePOVM hn A l.val) (M (point l z) r)
      (fun w => traceBit r.val (w (point l z))) id =
        disagree ρ (A l) (B l (pointIndex r z))
          (fun a => traceBit 1 ((pointIndex r z).val.1 * a.1 + (pointIndex r z).val.2 * a.2))
          id := by
  rw [affineLinePOVM_on, hB l r z, disagree, disagree, ← mapOutcome_id (M (point l z) r),
    prob_map hρ]
  simp only [mapOutcome_id, id_eq, extendLine_parameter, line_trace_eq]

omit [Algebra (ZMod 2) F] in
/-- Finite-sum interpretation of the line/point query law as uniform
within each line. This also handles the zero-mass non-lines. -/
theorem sum_line_points (f : Finset Point → Point → ℝ) :
    (∑ j : Finset Point × Point, FilterIteration.queryWeight EndToEnd.lineLaw j * f j.1 j.2) =
      ∑ l : Line F n, EndToEnd.lineLaw l.val * (𝔼 z : F, f l.val (point l z)) := by
  classical
  rw [Fintype.sum_prod_type]
  let b (S : Finset Point) : ℝ := EndToEnd.lineLaw S * (𝔼 x ∈ S, f S x)
  have hb (S : Finset Point) :
      (∑ x, FilterIteration.queryWeight EndToEnd.lineLaw (S, x) * f S x) = b S := by
    let c : ℝ := EndToEnd.lineLaw S * (S.card : ℝ)⁻¹
    have hset : (univ.filter (fun x : Point => x ∈ S)) = S := by ext x; simp
    calc
      _ = ∑ x, c * (if x ∈ S then f S x else 0) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ S
        · simp only [FilterIteration.queryWeight, ite_eq_left hx, one_div, c]
        · simp only [FilterIteration.queryWeight, ite_eq_right hx, zero_div, mul_zero, zero_mul]
      _ = c * ∑ x ∈ S, f S x := by rw [← mul_sum, ← sum_filter, hset]
      _ = b S := by
        simp only [b, c, expect, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, mul_assoc]
  simp only [hb]
  have hs : (∑ S : Finset Point, b S) = ∑ S ∈ EndToEnd.lines, b S := by
    symm
    apply sum_subset (subset_univ _)
    intro S _ hm
    simp only [b, EndToEnd.lineLaw, ite_eq_right hm, zero_mul]
  rw [hs, sum_subtype EndToEnd.lines (fun _ => Iff.rfl) b]
  refine sum_congr rfl fun l _ => ?_
  refine congrArg (fun a : ℝ => EndToEnd.lineLaw l.val * a) ?_
  rw [uniform_parameter]
  rw [expect_eq_inv_sum, ← sum_subtype _ (fun _ => Iff.rfl) (f l.val)]
  simp only [expect, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Fintype.card_coe]

/-- The affine one-bit line test has at most twice the punctured-line
prediction loss, with the exact uniform line law and public bit names. -/
theorem line_loss_le_punctured {ρ : Density} (hρ : ρ.PosSemidef) (hn : 0 < n)
    (A : Line F n → POVM (F × F) ι)
    (M : Point → NZ → POVM Bool κ) (B : Line F n → Index F → POVM Bool κ)
    (hB : ∀ l r z, B l (pointIndex r z) = M (point l z) r) :
    RecoveryNonzeroTrace.lineLoss ρ (affineLinePOVM hn A) M ≤
      2 * ∑ l : Line F n, EndToEnd.lineLaw l.val * puncturedLoss ρ (A l) (B l) := by
  let f (S : Finset Point) (p : Point) :=
    𝔼 r : NZ, disagree ρ (affineLinePOVM hn A S) (M p r)
      (fun w => traceBit r.val (w p)) id
  have hh : RecoveryNonzeroTrace.lineLoss ρ (affineLinePOVM hn A) M =
      ∑ l : Line F n, EndToEnd.lineLaw l.val * (𝔼 z : F, f l.val (point l z)) := by
    rw [← sum_line_points f]
    unfold RecoveryNonzeroTrace.lineLoss OneBitAnswers.bitLoss f
    simp only [← avg_eq_expect, avg, disagree, id_eq]
  rw [hh, mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hh' := condition_nonzero
    (fun i => disagree ρ (A l) (B l i) (fun a => traceBit 1 (i.val.1 * a.1 + i.val.2 * a.2)) id)
    (fun _ => disagree_nonneg hρ _ _ _ _)
  rw [RecoveryMaskMarginals.expect_comm] at hh'
  simp only [f, pointLoss_eq hρ hn A M B hB]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh'
    ((EndToEnd.lineLaw_isPairLaw (show 1 ≤ n from hn)).nonneg _)

/-- Choose one decoder at each line and integrate its checked bound under
the actual uniform affine-line law. -/
theorem choose_line_decoders {ρ : Density} (hn : 0 < n)
    (B : Line F n → Index F → POVM Bool κ) (δ : Line F n → ℝ) (K₃ : ℝ)
    (hdec : ∀ l, ∃ A : POVM (F × F) ι, puncturedLoss ρ A (B l) ≤ K₃ * δ l) :
    ∃ A : Line F n → POVM (F × F) ι,
      (∑ l : Line F n, EndToEnd.lineLaw l.val * puncturedLoss ρ (A l) (B l)) ≤
        K₃ * ∑ l : Line F n, EndToEnd.lineLaw l.val * δ l := by
  choose A hA using hdec
  refine ⟨A, ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hA l) ((EndToEnd.lineLaw_isPairLaw hn).nonneg _)

/-- Local recovery from the punctured decoder, at the paper's
absolute classical decoding constant and without extra trace losses. -/
theorem wordLocal_from_punctured {ρ : Density} (hρ : ρ.PosSemidef)
    (hρ₁ : ρ.trace = 1) (hn : 0 < n) (hq : 6400 ≤ Fintype.card F)
    (A : Line F n → POVM (F × F) ι)
    (M : Point → NZ → POVM Bool κ) (B : Line F n → Index F → POVM Bool κ)
    (hB : ∀ l r z, B l (pointIndex r z) = M (point l z) r) {K₃ δ : ℝ}
    (hdec : (∑ l : Line F n, EndToEnd.lineLaw l.val * puncturedLoss ρ (A l) (B l)) ≤ K₃ * δ) :
    Nonempty (RecoveryAffineDecoder.WordLocal ρ M
      ((2 * (12 * EndToEnd.blockConstant 100 + 9) * K₃) * δ)) := by
  have hq' : 3 ≤ Fintype.card F := by omega
  have hcl : EndToEnd.Classical (EndToEnd.code F n 1) EndToEnd.lineLaw 100 :=
    EndToEnd.affine_line_classical_absolute (show 1 ≤ n from hn) (by omega)
  have hl := (line_loss_le_punctured hρ hn A M B hB).trans
    (mul_le_mul_of_nonneg_left hdec (by norm_num))
  have hw := RecoveryNonzeroTrace.wordLocal_of_lineLoss hρ hρ₁
    (show 1 ≤ n from hn) hq' 100 (by norm_num) hcl (affineLinePOVM hn A) M
    (affineLinePOVM_legal hn A) hl
  rwa [show (12 * EndToEnd.blockConstant 100 + 9) * (2 * (K₃ * δ)) =
    (2 * (12 * EndToEnd.blockConstant 100 + 9) * K₃) * δ by ring] at hw

end Papers.LowTotalDegree.BCSHalting.RecoveryLineAdapter
