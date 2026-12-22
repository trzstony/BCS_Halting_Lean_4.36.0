module

public import Papers.LowTotalDegree.ExactGapProjection
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Conditional expectation for the zero-slack argument

Powers of the agreement channel converge to its fixed-point projection. The projection is
positive and unital and preserves the commutant of any matrix commuting with the supported
observables. Its images of the original observables are therefore commuting contractions.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix Finset Choi ChoiMap Filter
open scoped Topology ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (S : Setup d ι)

local notation "M" => Matrix d d ℂ
local notation "CM" => Matrix (d × d) (d × d) ℂ

/-- One step of the uncompressed averaging channel on matrices. -/
noncomputable def gapCheck (X : M) : M := X - S.L X

/-- The fixed-point projection of the uncompressed averaging channel. -/
noncomputable def gapFixed (X : M) : M := unvec (S.gapE *ᵥ hvec X)

lemma gapCheck_conj (X : M) :
    S.gapCheck X = ∑ j : ι × Bool, (S.ν j.1 : ℂ) •
      (S.Pj j.1 j.2 * X * S.Pj j.1 j.2) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [← Finset.smul_sum, S.sum_nu_Pj_conj, gapCheck]

lemma gapCheck_herm {X : M} (hX : X.IsHermitian) : (S.gapCheck X).IsHermitian :=
  hX.sub (S.L_herm hX)

lemma gapCheck_psd {X : M} (hX : X.PosSemidef) : (S.gapCheck X).PosSemidef := by
  classical
  rw [S.gapCheck_conj]
  refine posSemidef_sum _ fun j _ => ?_
  have h := (hX.mul_mul_conjTranspose_same (S.Pj j.1 j.2)).smul (S.ν_nonneg j.1)
  simpa only [S.Pj_herm, rsmul] using h

lemma gapCheck_one : S.gapCheck 1 = 1 := by
  unfold gapCheck
  have hu : S.U 1 = 1 := by
    rw [S.U_apply]
    simp only [Matrix.mul_one, S.B_sq]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, S.ν_sum, Complex.ofReal_one, one_smul]
  rw [S.L_apply, hu, sub_self, smul_zero, sub_zero]

lemma gapCheck_add (X Y : M) : S.gapCheck (X + Y) = S.gapCheck X + S.gapCheck Y := by
  simp only [gapCheck, map_add]
  abel

lemma gapCheck_sub (X Y : M) : S.gapCheck (X - Y) = S.gapCheck X - S.gapCheck Y := by
  simp only [gapCheck, map_sub]
  abel

lemma gapJ_eq_fc : S.gapJ = Spec.fc S.gapL_psd.isHermitian (fun x => 1 - x) := by
  rw [Spec.fc_sub, Spec.fc_one, Spec.fc_id', gapL, sub_sub_cancel]

lemma gapJ_pow_eq_fc (k : ℕ) :
    S.gapJ ^ k = Spec.fc S.gapL_psd.isHermitian (fun x => (1 - x) ^ k) := by
  induction k with
  | zero => simp only [pow_zero, Spec.fc_one]
  | succ k ih =>
    rw [pow_succ', ih]
    conv_lhs => rw [S.gapJ_eq_fc]
    rw [Spec.fc_mul]
    simp only [pow_succ']

/-- The transfer powers converge to the projection onto the unit eigenspace. -/
theorem gapJ_tendsto : Tendsto (fun k : ℕ => S.gapJ ^ k) atTop (𝓝 S.gapE) := by
  let h := S.gapL_psd.isHermitian
  have hc : (1 - S.gapL).PosSemidef := by
    simpa only [gapL, sub_sub_cancel] using S.gapJ_psd
  have ht (i : d × d) :
      Tendsto (fun k : ℕ => (1 - Spec.ev h i) ^ k) atTop (𝓝 (gapChar (Spec.ev h i))) := by
    by_cases hi : Spec.ev h i = 0
    · simpa only [hi, sub_zero, one_pow, gapChar, ite_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · have hp := (Spec.ev_nonneg h S.gapL_psd i).lt_of_ne (Ne.symm hi)
      have h1 : Spec.ev h i ≤ 1 := Spec.ev_le h (by simpa only [Complex.ofReal_one, one_smul]
        using hc) i
      simp only [gapChar, hi, ite_false]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 h1) (by linarith)
  simp_rw [S.gapJ_pow_eq_fc, gapE, Spec.fc]
  exact tendsto_finsetSum _ fun i _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (ht i)).smul tendsto_const_nhds

lemma gapJ_iterate_vec [Nonempty d] (k : ℕ) (X : M) :
    (S.gapJ ^ k) *ᵥ hvec X = hvec ((S.gapCheck^[k]) X) := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec, Function.iterate_zero_apply]
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, S.gapJ_vec, Function.iterate_succ_apply']; rfl

/-- Operator-level convergence of the repeated check to the fixed-point map. -/
theorem gapFixed_tendsto [Nonempty d] (X : M) :
    Tendsto (fun k : ℕ => (S.gapCheck^[k]) X) atTop (𝓝 (S.gapFixed X)) := by
  have hc : Continuous (fun Y : CM => unvec (Y *ᵥ hvec X)) := by
    unfold unvec
    exact continuous_matrix fun i j =>
      (continuous_apply (i, j)).comp (continuous_id.matrix_mulVec continuous_const)
  have ht := (hc.tendsto _).comp S.gapJ_tendsto
  simpa only [Function.comp_def, S.gapJ_iterate_vec, show ∀ Y : M, unvec (hvec Y) = Y from
    fun _ => rfl, gapFixed] using ht

lemma gapFixed_isHermitian [Nonempty d] {X : M} (hX : X.IsHermitian) :
    (S.gapFixed X).IsHermitian := by
  refine Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto (S.gapFixed_tendsto X)
    (Eventually.of_forall fun k => ?_)
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact S.gapCheck_herm ih

lemma gapFixed_one_sub_psd [Nonempty d] {X : M} (hX : (1 - X).PosSemidef) :
    (1 - S.gapFixed X).PosSemidef := by
  have hcl : IsClosed {Y : M | (1 - Y).PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage (continuous_const.sub continuous_id)
  refine hcl.mem_of_tendsto (S.gapFixed_tendsto X) (Eventually.of_forall fun k => ?_)
  induction k with
  | zero => exact hX
  | succ k ih =>
    change (1 - (S.gapCheck^[k + 1]) X).PosSemidef
    rw [Function.iterate_succ_apply']
    have ht := S.gapCheck_psd ih
    rwa [S.gapCheck_sub, S.gapCheck_one] at ht

lemma gapFixed_one_add_psd [Nonempty d] {X : M} (hX : (1 + X).PosSemidef) :
    (1 + S.gapFixed X).PosSemidef := by
  have hcl : IsClosed {Y : M | (1 + Y).PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage (continuous_const.add continuous_id)
  refine hcl.mem_of_tendsto (S.gapFixed_tendsto X) (Eventually.of_forall fun k => ?_)
  induction k with
  | zero => exact hX
  | succ k ih =>
    change (1 + (S.gapCheck^[k + 1]) X).PosSemidef
    rw [Function.iterate_succ_apply']
    have ht := S.gapCheck_psd ih
    rwa [S.gapCheck_add, S.gapCheck_one] at ht

lemma gapCheck_commute {X Y : M} (hx : Commute X Y)
    (hY : ∀ i, 0 < S.ν i → Commute (S.B i) Y) : Commute (S.gapCheck X) Y := by
  rw [S.gapCheck_conj]
  refine Commute.sum_left _ _ _ fun j _ => ?_
  by_cases hj : 0 < S.ν j.1
  · have hq : Commute (S.Pj j.1 j.2) Y := by
      unfold Pj
      exact ((Commute.one_left Y).add_left ((hY _ hj).smul_left _)).smul_left _
    exact ((hq.mul_left hx).mul_left hq).smul_left _
  · have hz : S.ν j.1 = 0 := (le_of_not_gt hj).antisymm (S.ν_nonneg _)
    rw [hz, Complex.ofReal_zero, zero_smul]
    exact Commute.zero_left _

lemma gapFixed_commute [Nonempty d] {X Y : M} (hx : Commute X Y)
    (hY : ∀ i, 0 < S.ν i → Commute (S.B i) Y) : Commute (S.gapFixed X) Y := by
  have hc : IsClosed {Z : M | Commute Z Y} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  refine hc.mem_of_tendsto (S.gapFixed_tendsto X) (Eventually.of_forall fun k => ?_)
  induction k with
  | zero => exact hx
  | succ k ih =>
    change Commute ((S.gapCheck^[k + 1]) X) Y
    rw [Function.iterate_succ_apply']
    exact S.gapCheck_commute ih hY

lemma gapL_fixed_zero [Nonempty d] (X : M) : S.L (S.gapFixed X) = 0 := by
  have h : hvec (S.L (S.gapFixed X)) = hvec (0 : M) := by
    rw [← S.gapL_vec]
    change S.gapL *ᵥ (S.gapE *ᵥ hvec X) = 0
    rw [mulVec_mulVec, S.gapL_mul_gapE, zero_mulVec]
  exact congrArg unvec h

lemma gapFixed_commutes_B [Nonempty d] (X : M) {i : ι} (hi : 0 < S.ν i) :
    Commute (S.B i) (S.gapFixed X) := by
  let Y := S.gapFixed X
  have hE : S.energy (fun _ : Unit => Y) = 0 := by
    rw [S.energy_eq]
    simp only [Fintype.sum_unique, Y, S.gapL_fixed_zero, Matrix.mul_zero, trace_zero,
      Complex.zero_re, zero_div]
  have he : ∑ j, S.ν j * (hs (S.B j * Y - Y * S.B j) / Fintype.card d) = 0 := by
    unfold energy lhs at hE
    simp only [Fintype.sum_unique] at hE
    linarith only [hE]
  have hi' := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (S.ν_nonneg j)
    (div_nonneg (hs_nonneg _) (Nat.cast_nonneg _)))).mp he i (mem_univ i)
  have hsq : hs (S.B i * Y - Y * S.B i) = 0 := by
    have h := (mul_eq_zero.mp hi').resolve_left hi.ne'
    have hd : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (div_eq_zero_iff.mp h).resolve_right hd
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rwa [← hs_eq_trace, Complex.ofReal_eq_zero]

/-- The projection is central on the supported observables. -/
theorem gapFixed_B_commute [Nonempty d] {i j : ι} (hi : 0 < S.ν i) :
    Commute (S.gapFixed (S.B i)) (S.gapFixed (S.B j)) :=
  S.gapFixed_commute (S.gapFixed_commutes_B _ hi) (fun _ ht => S.gapFixed_commutes_B _ ht)

end Papers.LowTotalDegree.Joint.Setup
