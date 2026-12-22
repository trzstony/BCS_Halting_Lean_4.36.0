module

public import Papers.LowTotalDegree.TransferKraus
public import Papers.LowTotalDegree.SpectralCut
import Mathlib.Tactic

/-! The parameter budget obtained from the spectral cut in the small-error case. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix Finset Choi ChoiMap

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype ι] (S : Setup d ι)

omit [Nonempty d] in
lemma energyP_cutEmbed {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    S.energyP hH t = S.energy (fun _ : Unit => Vb hH t * (Vb hH t)ᴴ) := rfl

/-- The normalized cut budget from the witness bound in Section 3. -/
theorem etaCut_le_of_cut {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ)
    [Nonempty (Below hH t)] {ε ζ v : ℝ}
    (h : S.energyP hH t + (√ε + ζ) ≤ v * cutMass hH t) :
    S.etaCut (Vb hH t) ε ζ ≤ v := by
  have hd : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card (Below hH t) := by exact_mod_cast Fintype.card_pos
  rw [S.energyP_cutEmbed, cutMass] at h
  unfold etaCut
  rw [div_le_iff₀ hn]
  have h' := mul_le_mul_of_nonneg_left h hd.le
  have he : (Fintype.card d : ℝ) * (v * (Fintype.card (Below hH t) / Fintype.card d)) =
      v * Fintype.card (Below hH t) := by field_simp
  rw [he] at h'
  linarith only [h']

/-- Summing one-step mass losses gives the accumulated loss before restoring the marginals. -/
lemma mass_loss_iterate {m e : ℕ → ℝ} {β : ℝ}
    (hs : ∀ j, m j - m (j + 1) ≤ e j + 2 * β) (r : ℕ) :
    m 0 - m r ≤ (∑ j ∈ range r, e j) + 2 * r * β := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih, hs r]

/-- Useful form of the two numerical budgets in the closing argument. -/
theorem closing_budgets {A c ε ζ η β : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hc1 : c < 1)
    (hη0 : 0 ≤ η) (hβ : β ≤ η)
    (hsmall : ε ^ (1 / 4 : ℝ) + ζ ≤ c ^ 2 / (2 ^ 32 * A ^ 4))
    (hη : η ≤ 4 * (ε ^ (1 / 4 : ℝ) + ζ) / c) :
    let r := rLen A c
    let es := (1 / 2 ^ 10 : ℝ) / A
    32 * A ≤ (r : ℝ) ∧ (32 : ℝ) ≤ r ∧
      r * η ≤ 136 / (2 ^ 32 * A ^ 3) ∧
      r * η ≤ (1 / 2 ^ 14) * es / A ^ 2 ∧
      r * η ≤ (1 / 2 ^ 14) * es ∧
      β ≤ (1 / 2 ^ 12) * es := by
  let r := rLen A c
  let es := (1 / 2 ^ 10 : ℝ) / A
  change 32 * A ≤ (r : ℝ) ∧ (32 : ℝ) ≤ r ∧
    r * η ≤ 136 / (2 ^ 32 * A ^ 3) ∧ r * η ≤ (1 / 2 ^ 14) * es / A ^ 2 ∧
    r * η ≤ (1 / 2 ^ 14) * es ∧ β ≤ (1 / 2 ^ 12) * es
  obtain ⟨hr₁, hr₂⟩ := r_bounds hc (by linarith : c ≤ A)
  have hA0 : 0 < A := by linarith
  have hrA : 32 * A ≤ (r : ℝ) := by
    apply LE.le.trans _ hr₁
    exact le_div_self (by positivity) hc (by linarith)
  have hr32 : (32 : ℝ) ≤ r := by linarith
  obtain ⟨hb₁, hb₂⟩ := budget hA hc hη0 hsmall hη hr₂
  have hb₃ := hb₁.trans hb₂
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hb₄ := hb₃.trans (div_le_self (by positivity : 0 ≤ (1 / 2 ^ 14) * es) hA2)
  have hb₅ : β ≤ (1 / 2 ^ 12) * es := by
    have hηr : η ≤ (r : ℝ) * η := by
      nlinarith only [hη0, hr32, mul_nonneg hη0 (show 0 ≤ (r : ℝ) - 1 by linarith)]
    refine hβ.trans (hηr.trans (hb₄.trans ?_))
    change (1 / 2 ^ 14 : ℝ) * es ≤ (1 / 2 ^ 12) * es
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨hrA, hr32, hb₁, hb₃, hb₄, hb₅⟩

end Papers.LowTotalDegree.Joint.Setup
