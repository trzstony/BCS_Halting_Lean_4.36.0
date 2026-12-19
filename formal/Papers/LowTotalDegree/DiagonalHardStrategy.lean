module

public import Papers.LowTotalDegree.DiagonalLower
public import Papers.LowTotalDegree.DiagonalSampling
import Mathlib.Tactic

/-! The actual hard diagonal strategy and the mixed lower bound in Corollary 7.3. -/

@[expose] public section

namespace Papers.LowTotalDegree.DiagonalLower

open Finset EndToEnd DiagonalSampling

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

local notation "Pt" => Fin m → F

/-- The hard strategy labels a constant restriction by its value, and other lines by zero. -/
noncomputable def hardLine (j : Fin m) (d : ℕ) (b : Finset Pt) : Pt → F := by
  classical
  exact fun _ => if e : ∃ a, ∀ x ∈ b, hard j d x = a then e.choose else 0

theorem hardLine_legal (j : Fin m) (d : ℕ) (b : Finset Pt) :
    Legal (EndToEnd.code F m d) b (hardLine j d b) := by
  classical
  let a := hardLine j d b (0 : Pt)
  have he (x : Pt) : hardLine j d b x = a := rfl
  refine ⟨fun _ => a, ?_, fun x _ => he x⟩
  refine mem_filter.mpr ⟨mem_univ _, MvPolynomial.C a, ?_, ?_⟩
  · simp
  · simp

noncomputable def hardReject (j : Fin m) (d : ℕ) (b : Finset Pt) (x : Pt) : ℝ :=
  if hardLine j d b x = hard j d x then 0 else 1

theorem hardReject_fixed (j : Fin m) (d : ℕ) (x v : Pt) (hv : v j = 0) :
    hardReject j d (line x v) x = 0 := by
  classical
  have he : ∃ a, ∀ z ∈ line x v, hard j d z = a := by
    refine ⟨hard j d x, fun z hz => ?_⟩
    obtain ⟨t, rfl⟩ := mem_line.mp hz
    exact hard_along_fixed j x v hv t
  have hh := he.choose_spec x (mem_line_base x v)
  simp [hardReject, hardLine, he, hh]

/-- The hard deterministic strategy loses on at most the final prefix; the point check
has zero loss because the point answers of the two parties are equal. -/
theorem hard_sample_loss_le (hm : 0 < m) (d : ℕ) :
    diagAvg (F := F) (hardReject (lastIndex hm) d) ≤ 1 / (m : ℝ) := by
  classical
  unfold diagAvg
  refine (avg_mono univ (g := fun i : Fin m => if i = lastIndex hm then 1 else 0) ?_).trans ?_
  · intro i _
    by_cases hi : i = lastIndex hm
    · rw [ite_eq_left hi, ← avg_const (Finset.univ_nonempty (α := Pt)) 1]
      refine avg_mono _ fun x _ => ?_
      rw [← avg_const (prefixDirs_nonempty (F := F) i) 1]
      exact avg_mono _ (fun v _ => by unfold hardReject; split_ifs <;> norm_num)
    · rw [ite_eq_right hi, ← avg_const (Finset.univ_nonempty (α := Pt)) 0]
      refine avg_mono _ fun x _ => ?_
      rw [← avg_const (prefixDirs_nonempty (F := F) i) 0]
      refine avg_mono _ fun v hv => ?_
      rw [hardReject_fixed _ _ _ _]
      have hlast : i < lastIndex hm := by
        apply lt_of_le_of_ne _ hi
        have h := i.isLt
        change i.val ≤ m - 1
        omega
      exact (mem_filter.mp hv).2 _ hlast
  · unfold avg
    simp

/-- Mixing the hard branch with zero play at probability min(1,mδ) attains total error
at most δ while forcing at least 3p/4 error on point prediction, even conditioned on the seed. -/
theorem hard_mixture (hm : 0 < m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hq : 4 * (d + 1) ≤ Fintype.card F) :
    let p := min 1 ((m : ℝ) * δ)
    p * (2 / 3 * diagAvg (F := F) (hardReject (lastIndex hm) d)) ≤ δ ∧
      ∀ w : Pt → F, w ∈ EndToEnd.code F m d →
        (3 * p / 4 : ℝ) ≤ p *
          (((univ.filter fun x => w x ≠ hard (lastIndex hm) d x).card : ℝ) /
            (Fintype.card F : ℝ) ^ m) := by
  dsimp only
  let p : ℝ := min 1 ((m : ℝ) * δ)
  have hp : 0 ≤ p := le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) hδ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · have he : 0 ≤ diagAvg (F := F) (hardReject (lastIndex hm) d) :=
      diagAvg_nonneg (fun _ _ => by unfold hardReject; split_ifs <;> norm_num)
    calc
      _ ≤ p * (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hard_sample_loss_le (F := F) hm d]) hp
      _ ≤ ((m : ℝ) * δ) * (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  · intro w hw
    calc
      _ = p * (3 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hard_mismatch (lastIndex hm) hw hq) hp

/-- The hard branch bound survives arbitrary randomization among global codewords. -/
theorem hard_mixture_randomized (hm : 0 < m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hq : 4 * (d + 1) ≤ Fintype.card F)
    (pword : (EndToEnd.code F m d) → ℝ) (hword : ∀ w, 0 ≤ pword w)
    (hone : ∑ w, pword w = 1) :
    let p := min 1 ((m : ℝ) * δ)
    (3 * p / 4 : ℝ) ≤ ∑ w : EndToEnd.code F m d, pword w * (p *
      (((univ.filter fun x => w.1 x ≠ hard (lastIndex hm) d x).card : ℝ) /
        (Fintype.card F : ℝ) ^ m)) := by
  dsimp only
  let p := min 1 ((m : ℝ) * δ)
  calc
    _ = ∑ w, pword w * (3 * p / 4) := by rw [← sum_mul, hone, one_mul]
    _ ≤ _ := sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left ((hard_mixture (F := F) hm hδ hq).2 w.1 w.2) (hword w)

end Papers.LowTotalDegree.DiagonalLower
