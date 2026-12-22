module

public import Papers.LowTotalDegree.TupleAxisMixed
public import Papers.LowTotalDegree.TupleAxisCharge
public import Papers.LowTotalDegree.TupleIndividualRelabel
import Mathlib.Tactic

/-! The individual-degree correction of a total-degree tuple. The point and
axis comparisons below are the actual comparison events, with an independent
uniform extra label kept fixed inside every projector argument. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling MvPolynomial Matrix Cslib.Quantum EndToEnd StrategyMatrix
open BCSHalting.RecoveryDistance (prob_map prob_mono prob_nonneg)
open scoped ComplexOrder

variable {F I L ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
  [Fintype L] [Nonempty L] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d D : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (I → F)
local notation "Word" => (Pt → Sym)
local notation "Axis" => (I → Fin (d + 1) → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Exact axis–point loss, with each axis chosen at the outer sum and each
extra label uniformly averaged in its conditional experiment. -/
noncomputable def individualAxisLoss (ρ : Density)
    (M : L → Fin (m + 1) → (Fin m → F) → POVM Axis ι) (B : Pt → POVM Sym κ) : ℝ :=
  ∑ j : Fin (m + 1), avg univ (fun l => avg univ (fun x =>
    MixedBlock.prob ρ (axisEvalPOVM (M l) j x) (B x) (· ≠ ·)))

private theorem avg_sum_axis_correction {J S : Type} [Fintype J] [Fintype S] (f : J → S → ℝ) :
    avg univ (fun j => ∑ s, f j s) = ∑ s, avg univ (fun j => f j s) := by
  simp only [avg, ← Finset.sum_div]
  congr 1
  exact sum_comm

set_option maxHeartbeats 800000 in
-- The matrix probabilities involve high-arity dependent function alphabets.
theorem actual_bad_axis_mass_upper {ρ : Density} (hρ : ρ.PosSemidef)
    (M : L → Fin (m + 1) → (Fin m → F) → POVM Axis ι) (B : Pt → POVM Sym κ)
    (P : POVM Word ι) (Q : POVM Word κ) (hM : ∀ l j y, IsProjPOVM (M l j y))
    (hB : ∀ x, IsProjPOVM (B x)) (hP : IsProjPOVM P) (hQ : IsProjPOVM Q)
    (bad : Finset Word) (j : Word → Fin (m + 1)) {e : ℝ}
    (he₁ : avg univ (fun x => MixedBlock.prob ρ P (B x) (fun g b => g x ≠ b)) ≤ e)
    (he₂ : MixedBlock.prob ρ P Q (· ≠ ·) ≤ e) :
    (∑ k : Fin (m + 1), avg univ (fun l => avg univ (fun x =>
      MixedBlock.prob ρ (axisEvalPOVM (M l) k x) Q (fun a w => w ∈ bad ∧ j w = k ∧ a ≠ w x)))) ≤
      3 * (3 * e + 2 * individualAxisLoss ρ M B) := by
  classical
  let Pₓ (x : Pt) := mapOutcome (fun w : Word => w x) P
  have hePoint (x : Pt) :
      MixedBlock.prob ρ (Pₓ x) (B x) (· ≠ ·) =
        MixedBlock.prob ρ P (B x) (fun g b => g x ≠ b) := by
    have he := prob_map hρ P (B x) (fun w : Word => w x) id (· ≠ ·)
    simpa only [mapOutcome_id, id_eq] using he
  have heSame (x : Pt) :
      MixedBlock.prob ρ (Pₓ x) Q (fun b w => w ∈ bad ∧ b ≠ w x) ≤ e := by
    have hm := prob_map hρ P Q (fun w : Word => w x) id (fun b w => w ∈ bad ∧ b ≠ w x)
    rw [mapOutcome_id] at hm
    change MixedBlock.prob ρ (Pₓ x) Q _ = _ at hm
    rw [hm]
    exact (prob_mono hρ P Q (fun g w hg he => hg.2 (congrArg (fun w => w x) he))).trans he₂
  have hAt (l : L) (x : Pt) := axis_offending_mixed_upper hρ Q hQ bad (fun w => w x) j
    (Pₓ x) (B x) (fun k => axisEvalPOVM (M l) k x)
    (mapOutcome_isProj _ _ hP) (hB x) (fun k => mapOutcome_isProj _ _ (hM l k _))
  have hAt' (l : L) (x : Pt) := (hAt l x).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (heSame x) le_rfl) le_rfl) (by norm_num : (0 : ℝ) ≤ 3))
  have ha := avg_mono univ fun l (_ : l ∈ (univ : Finset L)) =>
    avg_mono univ fun x (_ : x ∈ (univ : Finset Pt)) => hAt' l x
  simp only [hePoint, avg_scale, avg_add, avg_sum_axis_correction,
    avg_const (univ_nonempty : (univ : Finset Pt).Nonempty),
    avg_const (univ_nonempty : (univ : Finset L).Nonempty)] at ha
  unfold individualAxisLoss
  linarith only [ha, he₁]

/-- The code of genuine individual-degree tuples obtained by restricting the
recovered total-degree word alphabet. -/
def IndividualTuple (hq : D < Fintype.card F) (w : Word) : Prop :=
  w ∈ tupleCode F I (m + 1) D ∧ ∀ i j, (axisTupleLabel hq w i).degreeOf j ≤ d

private theorem axis_zero_good (hq : D < Fintype.card F) :
    IndividualTuple (d := d) hq (0 : Word) := by
  classical
  have hCode : (0 : Pt → F) ∈ EndToEnd.code F (m + 1) D := by
    simp only [EndToEnd.code, mem_filter, mem_univ, true_and]
    exact ⟨0, by simp, by simp⟩
  have hw : (0 : Word) ∈ tupleCode F I (m + 1) D := (mem_tupleCode _).mpr fun _ => hCode
  refine ⟨hw, fun i j => ?_⟩
  let w : {f // f ∈ EndToEnd.code F (m + 1) D} := ⟨0, hCode⟩
  have hh := RevisedTensor.code_label_unique hq w
  have hzero : axisTupleLabel hq (0 : Word) i = 0 := by
    exact hh.unique
      ⟨axisTupleLabel_degree hq (0 : Word) i,
        fun x => (axisTupleLabel_eval hq (0 : Word) hw i x).symm⟩
      ⟨by simp, by simp [w]⟩
  simp [hzero]

set_option maxHeartbeats 1500000 in
-- Assembling the finite masked masses requires nested function-alphabet rewriting.
/-- The exact constant of the manuscript's individual-degree correction, after
the initial diagonal total-degree extraction. No extra axis soundness input is
used; only the losses of the tested comparisons and the recovered tuple. -/
theorem individual_degree_axis_correction [Nonempty I] {ρ : Density} (hρ : ρ.PosSemidef)
    (hq : 2 * D + 1 ≤ Fintype.card F)
    (M : L → Fin (m + 1) → (Fin m → F) → POVM Axis ι)
    (A : Pt → POVM Sym ι) (B : Pt → POVM Sym κ)
    (P : POVM Word ι) (Q : POVM Word κ)
    (hM : ∀ l j y, IsProjPOVM (M l j y)) (hB : ∀ x, IsProjPOVM (B x))
    (hP : IsProjPOVM P) (hQ : IsProjPOVM Q)
    (hSupport : ∀ w, w ∉ tupleCode F I (m + 1) D → Q.effect w = 0)
    {K e δ : ℝ} (hδ : 0 ≤ δ) (he : e ≤ 18 * K * (m + 1 : ℕ) * δ)
    (hPoint : avg univ (fun x => MixedBlock.prob ρ (A x) (B x) (· ≠ ·)) ≤ 9 * δ)
    (he₁ : avg univ (fun x => MixedBlock.prob ρ P (B x) (fun g b => g x ≠ b)) ≤ e)
    (he₂ : MixedBlock.prob ρ P Q (· ≠ ·) ≤ e)
    (hAxis : individualAxisLoss ρ M B ≤ 9 * (m + 1 : ℕ) * δ) :
    ∃ GA : POVM Word ι, ∃ GB : POVM Word κ, IsProjPOVM GA ∧ IsProjPOVM GB ∧
      (∀ w, ¬IndividualTuple (d := d) (show D < Fintype.card F by omega) w →
        GA.effect w = 0 ∧ GB.effect w = 0) ∧
      avg univ (fun x => MixedBlock.prob ρ GA (B x) (fun w b => w x ≠ b)) ≤
        (756 * K + 252) * (m + 1 : ℕ) * δ ∧
      avg univ (fun x => MixedBlock.prob ρ (A x) GB (fun a w => a ≠ w x)) ≤
        (756 * K + 252) * (m + 1 : ℕ) * δ ∧
      MixedBlock.prob ρ GA GB (· ≠ ·) ≤ (756 * K + 252) * (m + 1 : ℕ) * δ := by
  classical
  have hq' : D < Fintype.card F := by omega
  let badWord (w : Word) := ∃ i j, d < (axisTupleLabel hq' w i).degreeOf j
  let bad : Finset Word := univ.filter badWord
  have hb (w : Word) : w ∈ bad ↔ badWord w := by simp [bad]
  let i (w : Word) := if hw : badWord w then hw.choose else Classical.choice inferInstance
  let j (w : Word) : Fin (m + 1) := if hw : badWord w then hw.choose_spec.choose else 0
  have hOff (w : Word) (hw : w ∈ bad) :
      d < (axisTupleLabel hq' w (i w)).degreeOf (j w) := by
    have h := (hb w).mp hw
    simpa only [i, j, dite_eq_left h] using h.choose_spec.choose_spec
  have hLower (l : L) := actual_axis_bad_mass_lower hρ (M l) Q P hq' hSupport bad i j hOff
  have hl := avg_mono univ fun l (_ : l ∈ (univ : Finset L)) => hLower l
  rw [avg_const (univ_nonempty : (univ : Finset L).Nonempty), avg_sum_axis_correction] at hl
  have hu := actual_bad_axis_mass_upper hρ M B P Q hM hB hP hQ bad j he₁ he₂
  let wB := MixedBlock.prob ρ P Q (fun _ w => w ∈ bad)
  have h0 : 0 ≤ wB := prob_nonneg hρ _ _ _
  have hΔ : (1 : ℝ) / 4 ≤ 1 - (D : ℝ) / Fintype.card F := by
    have hq₀ : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    have hq₂ : (2 : ℝ) * D ≤ Fintype.card F := by exact_mod_cast (show 2 * D ≤ _ by omega)
    have hi : (D : ℝ) / Fintype.card F ≤ 1 / 2 := (div_le_iff₀ hq₀).mpr (by linarith)
    linarith
  have hw : wB ≤ 36 * e + 216 * (m + 1 : ℕ) * δ := by
    have hh := (mul_le_mul_of_nonneg_right hΔ h0).trans (hl.trans hu)
    linarith only [hh, hAxis]
  have hbad :
      MixedBlock.prob ρ P Q (fun _ w => ¬IndividualTuple (d := d) hq' w) ≤ wB := by
    refine prob_mono_supported hρ _ _ (fun _ w _ hwn hz => (hb w).mpr ?_)
    have hb : w ∈ tupleCode F I (m + 1) D := not_not.mp (fun h => hwn (hSupport w h))
    by_contra hh
    exact hz ⟨hb, fun ii jj => Nat.le_of_not_gt (fun hi => hh ⟨ii, jj, hi⟩)⟩
  exact individual_degree_relabel hρ A B P Q hP hQ (fun w => ¬IndividualTuple (d := d) hq' w)
    0 (not_not.mpr (axis_zero_good hq')) (m + 1 : ℕ)
    (by exact_mod_cast (show 1 ≤ m + 1 by omega)) hδ
    ((prob_nonneg hρ _ _ _).trans he₂) hPoint he₁ he₂ hbad hw he

end Papers.LowTotalDegree.Tuple
