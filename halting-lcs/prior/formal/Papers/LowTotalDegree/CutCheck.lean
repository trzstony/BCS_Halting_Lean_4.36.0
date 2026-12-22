module

public import Papers.LowTotalDegree.Subspace
public import Papers.LowTotalDegree.CheckOverlap
import Mathlib.Tactic

/-!
# Product-overlap contraction on the actual cut subspace

The compressed projections `Vᴴ Πᵢᶠ V` of section 4 of `revised/label-free-final.tex`,
with `V` any isometry. The range-uncertainty condition for these very projections is
the last conclusion of `Setup.exists_cut`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {d n ι : Type*} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype ι]

omit [DecidableEq d] [DecidableEq n] [Fintype ι] in
lemma ip_compress (V : Matrix d n ℂ) (B : Matrix d d ℂ) (u : n → ℂ) :
    ip u ((Vᴴ * B * V) *ᵥ u) = ip (V *ᵥ u) (B *ᵥ (V *ᵥ u)) := by
  simp only [ip, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]

variable (S : Setup d ι) (V : Matrix d n ℂ)

/-- The effect of a sign projection compressed to the cut subspace. -/
noncomputable def Setup.cutProjection (i : ι × Bool) : Matrix n n ℂ :=
  Vᴴ * S.Pj i.1 i.2 * V

omit [Fintype n] [DecidableEq n] in
lemma Setup.cutProjection_psd (i : ι × Bool) : (S.cutProjection V i).PosSemidef := by
  classical
  simpa only [Setup.cutProjection, Matrix.mul_assoc] using
    (S.Pj_psd i.1 i.2).conjTranspose_mul_mul_same V

omit [Fintype n] in
lemma Setup.cutProjection_compl (hV : Vᴴ * V = 1) (i : ι × Bool) :
    (1 - S.cutProjection V i).PosSemidef := by
  classical
  have he : 1 - S.cutProjection V i = S.cutProjection V (i.1, !i.2) := by
    simp only [Setup.cutProjection, ← S.one_sub_Pj, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hV]
  rw [he]
  exact S.cutProjection_psd V _

lemma Setup.cutProjection_sq_le (hV : Vᴴ * V = 1) (i : ι × Bool) :
    (S.cutProjection V i - S.cutProjection V i * S.cutProjection V i).PosSemidef := by
  have hp := S.cutProjection_psd V i
  have hq : (((1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - S.cutProjection V i).PosSemidef := by
    simpa using S.cutProjection_compl V hV i
  simpa using Spec.sq_le_smul hp.isHermitian hp hq

/-- The bias of one original involution on a vector in the range of the cut. -/
noncomputable def Setup.rangeBias (i : ι) (u : n → ℂ) : ℝ :=
  (ip (V *ᵥ u) (S.B i *ᵥ (V *ᵥ u))).re

lemma Setup.ip_cutProjection (hV : Vᴴ * V = 1) (i : ι) (f : Bool)
    (u : n → ℂ) (hu : nsq u = 1) :
    (ip u (S.cutProjection V (i, f) *ᵥ u)).re =
      (1 + (if f then 1 else -1) * S.rangeBias V i u) / 2 := by
  have he := ip_compress V (1 : Matrix d d ℂ) u
  rw [Matrix.mul_one, hV, Matrix.one_mulVec, ← nsq_eq, hu, Complex.ofReal_one] at he
  rw [Setup.cutProjection, ip_compress, Setup.rangeBias]
  rw [Matrix.one_mulVec] at he
  generalize V *ᵥ u = v at he ⊢
  unfold ip at he ⊢
  simp only [Setup.Pj, smul_mulVec, add_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_add, ← he]
  cases f <;> simp [sgn] <;> ring

lemma Setup.cutProjection_survival (hV : Vᴴ * V = 1)
    (i : ι) (f : Bool) (u : n → ℂ) (hu : nsq u = 1) :
    nsq (S.cutProjection V (i, f) *ᵥ u) ≤ (1 + (if f then 1 else -1) * S.rangeBias V i u) / 2 := by
  have hp := re_qf_nonneg (S.cutProjection_sq_le V hV (i, f)) u
  have he := congrArg Complex.re (nsq_mulVec (S.cutProjection V (i, f)) u)
  rw [(S.cutProjection_psd V (i, f)).isHermitian.eq, Complex.ofReal_re] at he
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hp
  change 0 ≤ (ip u (S.cutProjection V (i, f) *ᵥ u)).re -
    (ip u ((S.cutProjection V (i, f) * S.cutProjection V (i, f)) *ᵥ u)).re at hp
  rw [← he, S.ip_cutProjection V hV i f u hu] at hp
  linarith

lemma Setup.abs_rangeBias_le_one (hV : Vᴴ * V = 1) (i : ι) (u : n → ℂ) (hu : nsq u = 1) :
    |S.rangeBias V i u| ≤ 1 := by
  have hF := (nsq_nonneg _).trans (S.cutProjection_survival V hV i false u hu)
  have hT := (nsq_nonneg _).trans (S.cutProjection_survival V hV i true u hu)
  simp only [Bool.false_eq_true, ite_false, ite_true] at hF hT
  rw [abs_le]
  constructor <;> linarith

/-- **Section 4 overlap bound**, from the uncertainty bound on the range of the isometry. -/
theorem Setup.cutCheck_survival (hV : Vᴴ * V = 1) {c : ℝ}
    (hBias : ∀ u : n → ℂ, nsq u = 1 → ∑ i, S.ν i * |S.rangeBias V i u| ≤ 1 - c / 2)
    (u v : n → ℂ) (hu : nsq u = 1) (hv : nsq v = 1) :
    ∑ i : ι × Bool, S.ν i.1 * nsq (S.cutProjection V i *ᵥ u) *
      nsq (S.cutProjection V i *ᵥ v) ≤ 1 - c / 4 :=
  paired_survival_le S.ν_nonneg S.ν_sum (S.cutProjection V) u v
    (fun i => S.rangeBias V i u) (fun i => S.rangeBias V i v)
    (fun i => S.abs_rangeBias_le_one V hV i v hv)
    (fun i f => S.cutProjection_survival V hV i f u hu)
    (fun i f => S.cutProjection_survival V hV i f v hv) (hBias u hu)

omit [Fintype n] in
lemma Setup.sum_cutProjection (hV : Vᴴ * V = 1) :
    ∑ i : ι × Bool, (S.ν i.1 : ℂ) • S.cutProjection V i = 1 := by
  classical
  simp only [Setup.cutProjection, Fintype.sum_prod_type, ← Finset.smul_sum, ← Matrix.sum_mul,
    ← Matrix.mul_sum, S.sum_Pj, Matrix.mul_one, hV]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, S.ν_sum, Complex.ofReal_one, one_smul]

/-- Positivity of the missing identity marginal of `𝒟` on the cut. -/
theorem Setup.sum_cutProjection_sq_le (hV : Vᴴ * V = 1) :
    (1 - ∑ i : ι × Bool, (S.ν i.1 : ℂ) •
      (S.cutProjection V i * S.cutProjection V i)).PosSemidef := by
  rw [← S.sum_cutProjection V hV, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun i _ => ?_
  rw [← smul_sub, ← rsmul]
  exact (S.cutProjection_sq_le V hV i).smul (S.ν_nonneg i.1)

/-- Each individual compressed projection is a Hermitian contraction. -/
theorem Setup.cutProjection_isContractive (hV : Vᴴ * V = 1) (i : ι × Bool) :
    (1 - S.cutProjection V i * S.cutProjection V i).PosSemidef := by
  have hp := (S.cutProjection_compl V hV i).add (S.cutProjection_sq_le V hV i)
  rw [sub_add_sub_cancel] at hp
  exact hp

end Papers.LowTotalDegree.Joint
