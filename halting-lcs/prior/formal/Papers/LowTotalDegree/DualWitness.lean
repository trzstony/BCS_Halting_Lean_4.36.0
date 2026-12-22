module

public import Papers.LowTotalDegree.Spectral
public import Papers.LowTotalDegree.Comparison
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-!
# A dual witness (`label-free-final`, Section 3, "A dual witness")

Source: revised `label-free-final.tex`, Section 3, first two paragraphs.

For a sign string `s ∈ {±1}^ι` put `A_s = E_i s_i B_i`. The value of a POVM `F` labeled by sign
strings is `∑_s τ(F_s A_s)`, the correlation of Theorem `th:main`. Let `V*` be the maximal value.
The source takes a supporting hyperplane of the hull of the graph of `f(σ) = E_i|tr(σB_i)|`. Here
the same dual object is produced by separating the point `(I, V* + δ)` from the compact convex
image of bounded positive families, and letting `δ → 0` by compactness: a Hermitian `H` with
`H ⪰ A_s` for every `s` and `τH ≤ V*`. For an optimal POVM the nonnegative traces of
`(H − A_s)F_s` sum to zero, so `H F_s = A_s F_s`, `H = ∑_s A_s F_s = E_j B_j T_j` with
`T_j = ∑_s s_j F_s`, and `0 ⪯ H ⪯ I`.

## Main results

* `Setup.exists_opt` — an optimal POVM.
* `Setup.exists_dual` — the dual witness `H`.
* `Setup.slack` — `(H − A_s) b = 0` for every rank-one atom `b b^*` of `F_s`.
* `Setup.H_psd`, `Setup.H_le_one`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Filter Topology Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ### Generic helpers -/

section Help

variable {m : Type*} [Fintype m]

/-- Entries of a positive matrix: `|X_{ij}| ≤ (X_{ii} + X_{jj})/2`. -/
lemma psd_entry_le {X : Matrix m m ℂ} (hX : X.PosSemidef) (i j : m) :
    ‖X i j‖ ≤ ((X i i).re + (X j j).re) / 2 := by
  obtain ⟨b, hb⟩ := psd_gram hX
  have hd : ∀ z, (X z z).re = ∑ k, ‖b k z‖ ^ 2 := fun z => by
    rw [hb]
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Complex.re_sum,
      RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h1 : ‖X i j‖ ≤ ∑ k, ‖b k i‖ * ‖b k j‖ := by
    rw [hb]
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    rw [norm_mul, norm_star]
  rw [hd, hd, ← Finset.sum_add_distrib, Finset.sum_div]
  exact h1.trans (sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖b k i‖ - ‖b k j‖)])

lemma psd_diag_re_nonneg {X : Matrix m m ℂ} (hX : X.PosSemidef) (i : m) : 0 ≤ (X i i).re :=
  (Complex.nonneg_iff.mp hX.diag_nonneg).1

/-- A positive matrix of zero trace vanishes. -/
lemma psd_eq_zero_of_trace {X : Matrix m m ℂ} (hX : X.PosSemidef) (h : X.trace.re ≤ 0) :
    X = 0 := by
  have hd : ∀ i, (X i i).re = 0 := fun i => by
    have h0 : ∑ j, (X j j).re ≤ 0 := by simpa [Matrix.trace, Complex.re_sum] using h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => psd_diag_re_nonneg hX j).mp
      (le_antisymm h0 (sum_nonneg fun j _ => psd_diag_re_nonneg hX j)) i (mem_univ _)
    exact this
  ext i j
  have := psd_entry_le hX i j
  rw [hd, hd] at this
  simpa using norm_le_zero_iff.mp (by linarith [norm_nonneg (X i j)])

/-- `Re ⟨v, X v⟩ = 0` for positive `X` forces `X v = 0`. -/
lemma psd_mulVec_eq_zero {X : Matrix m m ℂ} (hX : X.PosSemidef) {v : m → ℂ}
    (h : (star v ⬝ᵥ (X *ᵥ v)).re = 0) : X *ᵥ v = 0 := by
  refine hX.dotProduct_mulVec_zero_iff.mp ?_
  have him := (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg v)).2
  exact Complex.ext h him.symm

lemma re_qf_nonneg {X : Matrix m m ℂ} (hX : X.PosSemidef) (v : m → ℂ) :
    0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re := hX.re_dotProduct_nonneg v

/-- A real-linear functional on matrices is `X ↦ Re tr(Y X)` for some `Y`. -/
lemma exists_trace_rep [DecidableEq m] (φ : Matrix m m ℂ →ₗ[ℝ] ℝ) :
    ∃ Y : Matrix m m ℂ, ∀ X, φ X = (Y * X).trace.re := by
  refine ⟨Matrix.of fun j i => (φ (single i j 1) : ℂ) - Complex.I * φ (single i j Complex.I),
    fun X => ?_⟩
  have hX : X = ∑ i, ∑ j,
      ((X i j).re • single i j (1 : ℂ) + (X i j).im • single i j Complex.I) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ext a b
    simp only [single_apply, Matrix.add_apply, Matrix.smul_apply]
    split_ifs <;> apply Complex.ext <;> simp
  conv_lhs => rw [hX]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

end Help

instance {m : Type*} [Fintype m] : LocallyConvexSpace ℝ (Matrix m m ℂ) :=
  inferInstanceAs (LocallyConvexSpace ℝ (m → m → ℂ))

/-! ### Sign strings and the value of a POVM -/

/-- `sgn(true) = 1`, `sgn(false) = −1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The string with every sign flipped. -/
def flipS {ι : Type*} (s : ι → Bool) : ι → Bool := fun i => !s i

/-- A POVM labeled by sign strings. -/
def IsPOVM {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → Matrix d d ℂ) : Prop :=
  (∀ s, (F s).PosSemidef) ∧ ∑ s, F s = 1

namespace Setup

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] (S : Setup d ι)

/-- `A_s = E_i s_i B_i`. -/
noncomputable def As (s : ι → Bool) : Matrix d d ℂ :=
  ∑ i, ((S.ν i * sgn (s i) : ℝ) : ℂ) • S.B i

lemma As_flip (s : ι → Bool) : S.As (flipS s) = - S.As s := by
  simp only [As, flipS, sgn_not, mul_neg, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]

lemma As_herm (s : ι → Bool) : (S.As s).IsHermitian := by
  unfold As IsHermitian
  rw [conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, S.Bstar, Complex.star_def, Complex.conj_ofReal]

/-- `τ` with real values. -/
noncomputable def tauR (X : Matrix d d ℂ) : ℝ := X.trace.re / Fintype.card d

lemma tauR_add (X Y : Matrix d d ℂ) : tauR (X + Y) = tauR X + tauR Y := by
  simp [tauR, add_div]

/-- The value `∑_s τ(F_s A_s)` of a family. -/
noncomputable def value (F : (ι → Bool) → Matrix d d ℂ) : ℝ := ∑ s, tauR (F s * S.As s)

/-- The value is the correlation of `th:main`, `∑_s E_i s_i τ(F_s B_i)`. -/
lemma value_eq (F : (ι → Bool) → Matrix d d ℂ) :
    S.value F = ∑ s, ∑ i, S.ν i * sgn (s i) * tauR (F s * S.B i) := by
  unfold value tauR As
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-- `‖B v‖² = ‖v‖²`. -/
lemma nsq_B (i : ι) (v : d → ℂ) : nsq (S.B i *ᵥ v) = nsq v := by
  have h := nsq_mulVec (S.B i) v
  rw [S.Bstar, S.B_sq, one_mulVec, ← nsq_eq] at h
  exact_mod_cast h

/-- `|⟨v, B v⟩| ≤ ‖v‖²`. -/
lemma abs_qf_B_le (i : ι) (v : d → ℂ) : ‖star v ⬝ᵥ (S.B i *ᵥ v)‖ ≤ nsq v := by
  have h := normSq_ip_le v (S.B i *ᵥ v)
  rw [S.nsq_B] at h
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
  calc √(Complex.normSq (star v ⬝ᵥ (S.B i *ᵥ v))) ≤ √(nsq v * nsq v) := Real.sqrt_le_sqrt h
    _ = nsq v := Real.sqrt_mul_self (nsq_nonneg v)

/-- `‖⟨v, A_s v⟩‖ ≤ ‖v‖²`. -/
lemma abs_qf_As_le (s : ι → Bool) (v : d → ℂ) : ‖star v ⬝ᵥ (S.As s *ᵥ v)‖ ≤ nsq v := by
  simp only [As, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖((S.ν i * sgn (s i) : ℝ) : ℂ) * (star v ⬝ᵥ (S.B i *ᵥ v))‖
      ≤ ∑ i, S.ν i * nsq v := sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sgn, mul_one,
          abs_of_nonneg (S.ν_nonneg i)]
        exact mul_le_mul_of_nonneg_left (S.abs_qf_B_le i v) (S.ν_nonneg i)
    _ = nsq v := by rw [← Finset.sum_mul, S.ν_sum, one_mul]

lemma nsq_eq_re (v : d → ℂ) : nsq v = (star v ⬝ᵥ v).re := by
  have := congrArg Complex.re (nsq_eq v)
  rwa [Complex.ofReal_re] at this

/-- `I + A_s ⪰ 0`. -/
lemma one_add_As_psd (s : ι → Bool) : (1 + S.As s).PosSemidef := by
  refine psd_of_re_nonneg (isHermitian_one.add (S.As_herm s)) fun v => ?_
  rw [add_mulVec, one_mulVec, dotProduct_add, Complex.add_re, ← nsq_eq_re]
  have h1 := S.abs_qf_As_le s v
  have h2 := Complex.abs_re_le_norm (star v ⬝ᵥ (S.As s *ᵥ v))
  rw [abs_le] at h2
  linarith [h2.1]

/-! ### An optimal POVM -/

/-- The half-half POVM on a string and its flip has value zero. -/
noncomputable def halfPOVM (s₀ : ι → Bool) : (ι → Bool) → Matrix d d ℂ := fun s =>
  (if s = s₀ then (1 / 2 : ℂ) • 1 else 0) + (if s = flipS s₀ then (1 / 2 : ℂ) • 1 else 0)

lemma half_psd : ((1 / 2 : ℂ) • (1 : Matrix d d ℂ)).PosSemidef :=
  PosSemidef.one.smul (by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))

lemma halfPOVM_isPOVM (s₀ : ι → Bool) : IsPOVM (d := d) (halfPOVM s₀) := by
  classical
  refine ⟨fun s => ?_, ?_⟩
  · unfold halfPOVM
    refine PosSemidef.add ?_ ?_ <;> split_ifs <;> first | exact half_psd | exact PosSemidef.zero
  · simp only [halfPOVM, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← add_smul]; norm_num

lemma halfPOVM_value (s₀ : ι → Bool) : S.value (halfPOVM s₀) = 0 := by
  classical
  have h0 : tauR (0 : Matrix d d ℂ) = 0 := by simp [tauR]
  simp only [value, halfPOVM, Matrix.add_mul, tauR_add, Finset.sum_add_distrib, ite_mul,
    Matrix.zero_mul, apply_ite tauR, h0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [S.As_flip, Matrix.mul_neg, Matrix.smul_mul, Matrix.one_mul]
  simp only [tauR, trace_neg, trace_smul, smul_eq_mul, Complex.neg_re]
  ring

omit S in
lemma povm_diag_le {F : (ι → Bool) → Matrix d d ℂ} (hF : IsPOVM F) (s : ι → Bool) (k : d) :
    (F s k k).re ≤ 1 := by
  have h : ∑ t, (F t k k).re = 1 := by
    have := congrArg (fun M : Matrix d d ℂ => (M k k).re) hF.2
    simp only [Matrix.sum_apply, Complex.re_sum, one_apply_eq, Complex.one_re] at this
    exact this
  rw [← h]
  exact single_le_sum (fun t _ => psd_diag_re_nonneg (hF.1 t) k) (mem_univ s)

omit S in
lemma isCompact_POVM : IsCompact {F : (ι → Bool) → Matrix d d ℂ | IsPOVM F} := by
  classical
  have hbox : IsCompact (Set.univ.pi fun _ : ι → Bool => Set.univ.pi fun _ : d =>
      Set.univ.pi fun _ : d => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _
  have hcl : IsClosed {F : (ι → Bool) → Matrix d d ℂ | IsPOVM F} := by
    have h1 : IsClosed {F : (ι → Bool) → Matrix d d ℂ | ∀ s, (F s).PosSemidef} := by
      have e : {F : (ι → Bool) → Matrix d d ℂ | ∀ s, (F s).PosSemidef} =
          ⋂ s, (fun F : (ι → Bool) → Matrix d d ℂ => F s) ⁻¹'
            {A : Matrix d d ℂ | A.PosSemidef} := by
        ext F; simp
      rw [e]
      exact isClosed_iInter fun s =>
        (isClosed_setOfPred_posSemidef (n := d) (R := ℂ)).preimage (continuous_apply s)
    have h2 : IsClosed {F : (ι → Bool) → Matrix d d ℂ | ∑ s, F s = 1} :=
      isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const
    exact h1.inter h2
  refine hbox.of_isClosed_subset hcl fun F hF s _ i _ j _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag : ∀ k, (F s k k).re ≤ 1 := fun k => povm_diag_le hF s k
  have := psd_entry_le (hF.1 s) i j
  linarith [hdiag i, hdiag j]

lemma continuous_value : Continuous S.value := by
  unfold value tauR
  refine continuous_finsetSum _ fun s _ => ?_
  exact (Complex.continuous_re.comp
    ((continuous_apply s).matrix_mul continuous_const).matrix_trace).div_const _

/-- **An optimal POVM exists** (compactness). -/
lemma exists_opt : ∃ F, IsPOVM F ∧ ∀ G, IsPOVM G → S.value G ≤ S.value F := by
  obtain ⟨F, hF, hmax⟩ := (isCompact_POVM (d := d) (ι := ι)).exists_isMaxOn
    ⟨halfPOVM (fun _ => true), halfPOVM_isPOVM (d := d) _⟩ S.continuous_value.continuousOn
  exact ⟨F, hF, fun G hG => hmax hG⟩


/-! ### Separation -/

omit S in
/-- Bounded positive families: `F_s ⪰ 0`, `∑_s tr F_s ≤ D`. -/
def Cset : Set ((ι → Bool) → Matrix d d ℂ) :=
  {F | (∀ s, (F s).PosSemidef) ∧ ∑ s, (F s).trace.re ≤ Fintype.card d}

omit S in
lemma convex_Cset : Convex ℝ (Cset (d := d) (ι := ι)) := by
  intro F hF G hG a b ha hb hab
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply]
    rw [rsmul, rsmul]
    exact ((hF.1 s).smul (by exact_mod_cast ha)).add ((hG.1 s).smul (by exact_mod_cast hb))
  · simp only [Pi.add_apply, Pi.smul_apply, trace_add, trace_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ s, (F s).trace.re + b * ∑ s, (G s).trace.re
        ≤ a * Fintype.card d + b * Fintype.card d :=
          add_le_add (mul_le_mul_of_nonneg_left hF.2 ha) (mul_le_mul_of_nonneg_left hG.2 hb)
      _ = Fintype.card d := by rw [← add_mul, hab, one_mul]

omit S in
lemma trace_re_le_of_Cset {F : (ι → Bool) → Matrix d d ℂ} (hF : F ∈ Cset) (s : ι → Bool) :
    (F s).trace.re ≤ Fintype.card d :=
  (single_le_sum (fun t _ => (Complex.nonneg_iff.mp (hF.1 t).trace_nonneg).1) (mem_univ s)).trans
    hF.2

omit S in
lemma diag_le_trace {X : Matrix d d ℂ} (hX : X.PosSemidef) (k : d) :
    (X k k).re ≤ X.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact single_le_sum (f := fun j => (X.diag j).re) (fun j _ => psd_diag_re_nonneg hX j)
    (mem_univ k)

omit S in
lemma isCompact_Cset : IsCompact (Cset (d := d) (ι := ι)) := by
  classical
  have hbox : IsCompact (Set.univ.pi fun _ : ι → Bool => Set.univ.pi fun _ : d =>
      Set.univ.pi fun _ : d => Metric.closedBall (0 : ℂ) (Fintype.card d)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _
  have hcl : IsClosed (Cset (d := d) (ι := ι)) := by
    have e : (Cset (d := d) (ι := ι)) =
        (⋂ s, (fun F : (ι → Bool) → Matrix d d ℂ => F s) ⁻¹'
          {A : Matrix d d ℂ | A.PosSemidef}) ∩
        {F | ∑ s, (F s).trace.re ≤ Fintype.card d} := by
      ext F; simp [Cset]
    rw [e]
    refine (isClosed_iInter fun s =>
      (isClosed_setOfPred_posSemidef (n := d) (R := ℂ)).preimage (continuous_apply s)).inter
      (isClosed_le ?_ continuous_const)
    exact continuous_finsetSum _ fun s _ =>
      Complex.continuous_re.comp ((continuous_apply s).matrix_trace)
  refine hbox.of_isClosed_subset hcl fun F hF s _ i _ j _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have := psd_entry_le (hF.1 s) i j
  have h1 := (diag_le_trace (hF.1 s) i).trans (trace_re_le_of_Cset hF s)
  have h2 := (diag_le_trace (hF.1 s) j).trans (trace_re_le_of_Cset hF s)
  linarith

omit S in
lemma tauR_smul_real (c : ℝ) (X : Matrix d d ℂ) : tauR ((c : ℂ) • X) = c * tauR X := by
  simp only [tauR, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc]

/-- `Λ(F) = (∑_s F_s, value F)`. -/
noncomputable def Lam : ((ι → Bool) → Matrix d d ℂ) →ₗ[ℝ] Matrix d d ℂ × ℝ where
  toFun F := (∑ s, F s, S.value F)
  map_add' F G := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, value, Matrix.add_mul, tauR_add,
      Prod.mk_add_mk]
  map_smul' c F := by
    refine Prod.ext ?_ ?_
    · simp [Finset.smul_sum]
    · change ∑ s, tauR ((c • F) s * S.As s) = c * ∑ s, tauR (F s * S.As s)
      rw [Finset.mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, rsmul, Matrix.smul_mul, tauR_smul_real]

lemma Lam_apply (F : (ι → Bool) → Matrix d d ℂ) : S.Lam F = (∑ s, F s, S.value F) := rfl

lemma continuous_Lam : Continuous S.Lam := by
  have : FiniteDimensional ℝ ((ι → Bool) → Matrix d d ℂ) := by
    have : FiniteDimensional ℝ (Matrix d d ℂ) := Module.Finite.matrix
    infer_instance
  exact S.Lam.continuous_of_finiteDimensional

/-- **The approximate dual witness**: a Hermitian `H ⪰ A_s` (all `s`) with `τH < V + δ`. -/
lemma exists_dual_approx {V : ℝ} (hV : ∀ F, IsPOVM F → S.value F ≤ V) (hV0 : 0 ≤ V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : Matrix d d ℂ, H.IsHermitian ∧ (∀ s, (H - S.As s).PosSemidef) ∧
      tauR H < V + δ := by
  classical
  set t := S.Lam '' Cset
  have htc : IsCompact t := isCompact_Cset.image S.continuous_Lam
  have htv : Convex ℝ t := convex_Cset.linear_image S.Lam
  have hx : ((1 : Matrix d d ℂ), V + δ) ∉ t := by
    rintro ⟨F, hF, hFx⟩
    rw [Lam_apply, Prod.mk.injEq] at hFx
    have := hV F ⟨hF.1, hFx.1⟩
    linarith [hFx.2]
  obtain ⟨f, u, hfx, hft⟩ := geometric_hahn_banach_point_closed htv htc.isClosed hx
  -- `f(X, t) = φ(X) + t y`
  set φ : Matrix d d ℂ →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ (Matrix d d ℂ) ℝ)
  set y : ℝ := f (0, 1)
  have hf : ∀ X (r : ℝ), f (X, r) = φ X + r * y := fun X r => by
    have : (X, r) = (X, (0 : ℝ)) + r • ((0 : Matrix d d ℂ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
    rfl
  have hu : u < 0 := by
    have h0 : (0 : (ι → Bool) → Matrix d d ℂ) ∈ Cset :=
      ⟨fun _ => PosSemidef.zero, by simp⟩
    have := hft _ ⟨0, h0, rfl⟩
    rwa [map_zero, map_zero] at this
  obtain ⟨Y, hY⟩ := exists_trace_rep φ
  set Yh : Matrix d d ℂ := (1 / 2 : ℂ) • (Y + Yᴴ)
  have hYh : Yh.IsHermitian := by
    unfold IsHermitian
    simp only [Yh, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    rw [add_comm]; congr 1; simp
  have hφ : ∀ v : d → ℂ, φ (vecMulVec v (star v)) = (star v ⬝ᵥ (Yh *ᵥ v)).re := fun v => by
    rw [hY, Matrix.trace_mul_comm, ← dotProduct_eq_trace]
    simp only [Yh, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
    rw [qf_conjTranspose]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    norm_num; ring
  have hφ1 : φ 1 = Yh.trace.re := by
    rw [hY, Matrix.mul_one]
    simp only [Yh, trace_smul, trace_add, trace_conjTranspose, smul_eq_mul, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    norm_num; ring
  clear_value Yh
  -- the separating inequality on rank-one atoms, after rescaling
  have hD : (0 : ℝ) < Fintype.card d ∨ Fintype.card d = 0 :=
    (Nat.eq_zero_or_pos _).symm.imp (fun h => by exact_mod_cast h) id
  have key : ∀ s (G : Matrix d d ℂ), G.PosSemidef →
      0 ≤ φ G + y * tauR (G * S.As s) + (-u) / Fintype.card d * G.trace.re := by
    intro s G hG
    by_cases h0 : G.trace.re ≤ 0
    · rw [psd_eq_zero_of_trace hG h0]; simp [tauR]
    push Not at h0
    have hDpos : (0 : ℝ) < Fintype.card d := by
      rcases hD with h | h
      · exact h
      · exfalso
        have := Fintype.card_eq_zero_iff.mp h
        have : G = 0 := by
          ext i j; exact (IsEmpty.false i).elim
        rw [this] at h0; simp at h0
    set lam : ℝ := Fintype.card d / G.trace.re
    have hlam : 0 < lam := div_pos hDpos h0
    have hmem : Pi.single s ((lam : ℂ) • G) ∈ Cset := by
      refine ⟨fun t => ?_, ?_⟩
      · by_cases hts : t = s
        · subst hts; simp only [Pi.single_eq_same]; exact hG.smul (by exact_mod_cast hlam.le)
        · simp only [Pi.single_eq_of_ne hts]; exact PosSemidef.zero
      · rw [Finset.sum_eq_single s (fun t _ hts => by simp [Pi.single_eq_of_ne hts])
          (by simp)]
        simp only [Pi.single_eq_same, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, lam]
        rw [div_mul_cancel₀ _ h0.ne']
    have := hft _ ⟨_, hmem, rfl⟩
    rw [Lam_apply, hf] at this
    have hs1 : ∑ t, Pi.single s ((lam : ℂ) • G) t = (lam : ℂ) • G := by
      rw [Finset.sum_eq_single s (fun t _ hts => by simp [Pi.single_eq_of_ne hts]) (by simp)]
      simp
    have hs2 : S.value (Pi.single s ((lam : ℂ) • G)) = lam * tauR (G * S.As s) := by
      rw [value, Finset.sum_eq_single s (fun t _ hts => by simp [Pi.single_eq_of_ne hts, tauR])
        (by simp)]
      simp only [Pi.single_eq_same, Matrix.smul_mul, tauR_smul_real]
    have hφs : φ ((lam : ℂ) • G) = lam * φ G := by rw [← rsmul, map_smul, smul_eq_mul]
    rw [hs1, hs2, hφs] at this
    have e : (-u) / Fintype.card d * G.trace.re = -u / lam := by
      simp only [lam]; field_simp
    rw [e]
    have : u / lam < φ G + y * tauR (G * S.As s) := by
      rw [div_lt_iff₀ hlam]; linarith
    have h2 : u / lam = -(-u / lam) := by ring
    linarith
  -- the matrices `M_s = Yh + (y/D) A_s + (−u/D) I` are positive
  have hM : ∀ s, (Yh + ((y / Fintype.card d : ℝ) : ℂ) • S.As s +
      (((-u) / Fintype.card d : ℝ) : ℂ) • 1).PosSemidef := by
    intro s
    refine psd_of_re_nonneg ?_ fun v => ?_
    · refine (hYh.add ?_).add ?_
      · unfold IsHermitian
        rw [conjTranspose_smul, (S.As_herm s).eq, Complex.star_def, Complex.conj_ofReal]
      · unfold IsHermitian
        rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    have := key s _ (posSemidef_vecMulVec_self_star v)
    rw [hφ] at this
    have ht1 : tauR (vecMulVec v (star v) * S.As s) =
        (star v ⬝ᵥ (S.As s *ᵥ v)).re / Fintype.card d := by
      rw [tauR, ← dotProduct_eq_trace]
    have ht2 : (vecMulVec v (star v)).trace.re = nsq v := by
      rw [trace_vecMulVec', Complex.ofReal_re]
    rw [ht1, ht2] at this
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
    rw [nsq_eq_re] at this
    have e : y * ((star v ⬝ᵥ (S.As s *ᵥ v)).re / Fintype.card d) =
        y / Fintype.card d * (star v ⬝ᵥ (S.As s *ᵥ v)).re := by ring
    linarith
  have hfx' : Yh.trace.re + (V + δ) * y < u := by rw [hf, hφ1] at hfx; exact hfx
  rcases le_or_gt 0 y with hy | hy
  · -- `y ≥ 0` is impossible
    exfalso
    set s₀ : ι → Bool := fun _ => true
    have hsum := (hM s₀).add (hM (flipS s₀))
    have htr := (Complex.nonneg_iff.mp hsum.trace_nonneg).1
    simp only [S.As_flip, smul_neg, trace_add, trace_neg, trace_smul, trace_one, smul_eq_mul,
      Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.natCast_re] at htr
    have hDle : (-u) / Fintype.card d * Fintype.card d ≤ -u := by
      rcases hD with h | h
      · rw [div_mul_cancel₀ _ h.ne']
      · rw [h]; simp; linarith
    have hVy : 0 ≤ (V + δ) * y := mul_nonneg (by linarith) hy
    nlinarith
  · -- `y < 0`: rescale
    set κ : ℝ := -y
    have hκ : 0 < κ := by simp [κ]; linarith
    refine ⟨(((Fintype.card d : ℝ) / κ : ℝ) : ℂ) • (Yh + (((-u) / Fintype.card d : ℝ) : ℂ) • 1),
      ?_, fun s => ?_, ?_⟩
    · unfold IsHermitian
      rw [conjTranspose_smul, conjTranspose_add, hYh.eq, conjTranspose_smul, conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    · rcases hD with h | h
      · have e : (((Fintype.card d : ℝ) / κ : ℝ) : ℂ) •
            (Yh + (((-u) / Fintype.card d : ℝ) : ℂ) • 1) - S.As s =
            (((Fintype.card d : ℝ) / κ : ℝ) : ℂ) • (Yh + ((y / Fintype.card d : ℝ) : ℂ) • S.As s +
              (((-u) / Fintype.card d : ℝ) : ℂ) • 1) := by
          have : (((Fintype.card d : ℝ) / κ : ℝ) : ℂ) * ((y / Fintype.card d : ℝ) : ℂ) = -1 := by
            rw [← Complex.ofReal_mul]
            have : (Fintype.card d : ℝ) / κ * (y / Fintype.card d) = -1 := by
              rw [div_mul_div_comm, mul_comm (Fintype.card d : ℝ) y, ← div_mul_div_comm,
                div_self h.ne', mul_one]
              simp only [κ]
              rw [div_neg, div_self hy.ne]
            rw [this]; simp
          have hc : (((Fintype.card d : ℝ) / κ : ℝ) : ℂ) • (((y / Fintype.card d : ℝ) : ℂ) •
              S.As s) = - S.As s := by rw [smul_smul, this, neg_one_smul]
          simp only [smul_add, hc]
          abel
        rw [e]
        exact (hM s).smul (by exact_mod_cast (div_pos h hκ).le)
      · have : IsEmpty d := Fintype.card_eq_zero_iff.mp h
        have e : ∀ X : Matrix d d ℂ, X = 0 := fun X => by ext i; exact (IsEmpty.false i).elim
        rw [e (_ - _)]; exact PosSemidef.zero
    · rw [tauR_smul_real]
      simp only [tauR, trace_add, trace_smul, trace_one, smul_eq_mul, Complex.add_re,
        Complex.re_ofReal_mul, Complex.natCast_re]
      rcases hD with h | h
      · have e : (Fintype.card d : ℝ) / κ * ((Yh.trace.re + -u / Fintype.card d *
            Fintype.card d) / Fintype.card d) = (Yh.trace.re - u) / κ := by
          field_simp; ring
        rw [e, div_lt_iff₀ hκ]
        simp only [κ] at *
        nlinarith
      · rw [h]; simp; linarith

instance {m : Type*} [Fintype m] : FirstCountableTopology (Matrix m m ℂ) :=
  inferInstanceAs (FirstCountableTopology (m → m → ℂ))

/-- **The dual witness** (Section 3): a Hermitian `H` with `H ⪰ A_s` for every `s` and
`τH ≤ V`, by compactness from the approximate ones. -/
lemma exists_dual {V : ℝ} (hV : ∀ F, IsPOVM F → S.value F ≤ V) (hV0 : 0 ≤ V) :
    ∃ H : Matrix d d ℂ, H.IsHermitian ∧ (∀ s, (H - S.As s).PosSemidef) ∧ tauR H ≤ V := by
  classical
  have hk : ∀ k : ℕ, ∃ H : Matrix d d ℂ, H.IsHermitian ∧ (∀ s, (H - S.As s).PosSemidef) ∧
      tauR H < V + 1 / ((k : ℝ) + 1) := fun k =>
    S.exists_dual_approx hV hV0 (by positivity)
  choose H hHh hHs hHt using hk
  set s₀ : ι → Bool := fun _ => true
  set R : ℝ := Fintype.card d * (V + 2) + 1
  -- boundedness
  have hbd : ∀ k i j, ‖H k i j‖ ≤ R := fun k i j => by
    have hP : (H k + 1).PosSemidef := by
      have := (hHs k s₀).add (S.one_add_As_psd s₀)
      rwa [show H k - S.As s₀ + (1 + S.As s₀) = H k + 1 by abel] at this
    have htr : (H k + 1).trace.re ≤ Fintype.card d * (V + 2) := by
      have h1 := hHt k
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [trace_add, trace_one, Complex.add_re, Complex.natCast_re]
      unfold tauR at h1
      rcases (Nat.eq_zero_or_pos (Fintype.card d)) with h0 | h0
      · have : IsEmpty d := Fintype.card_eq_zero_iff.mp h0
        simp [Matrix.trace]
      · have hDp : (0 : ℝ) < Fintype.card d := by exact_mod_cast h0
        rw [div_lt_iff₀ hDp] at h1
        nlinarith
    have he := psd_entry_le hP i j
    have hi := diag_le_trace hP i
    have hj := diag_le_trace hP j
    have h1 : ‖(H k + 1) i j‖ ≤ Fintype.card d * (V + 2) := by linarith
    have h2 : ‖H k i j‖ ≤ ‖(H k + 1) i j‖ + ‖(1 : Matrix d d ℂ) i j‖ := by
      have := norm_sub_le ((H k + 1) i j) ((1 : Matrix d d ℂ) i j)
      simpa using this
    have h3 : ‖(1 : Matrix d d ℂ) i j‖ ≤ 1 := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [one_apply_ne hij]
    linarith
  have hbox : IsCompact (Set.univ.pi fun _ : d => Set.univ.pi fun _ : d =>
      Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem : ∀ k, H k ∈ (Set.univ.pi fun _ : d => Set.univ.pi fun _ : d =>
      Metric.closedBall (0 : ℂ) R) := fun k i _ j _ => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hbd k i j
  obtain ⟨H₀, -, ψ, hψ, hlim⟩ := hbox.tendsto_subseq hmem
  refine ⟨H₀, ?_, fun s => ?_, ?_⟩
  · exact isClosed_setOfPred_isHermitian.mem_of_tendsto hlim
      (Eventually.of_forall fun k => hHh (ψ k))
  · exact (isClosed_setOfPred_posSemidef (n := d) (R := ℂ)).mem_of_tendsto
      (hlim.sub tendsto_const_nhds) (Eventually.of_forall fun k => hHs (ψ k) s)
  · have hcont : Continuous (tauR (d := d)) := by
      unfold tauR
      exact (Complex.continuous_re.comp continuous_id.matrix_trace).div_const _
    have h1 : Tendsto (fun k => tauR (H (ψ k))) atTop (𝓝 (tauR H₀)) :=
      (hcont.tendsto _).comp hlim
    have h2 : Tendsto (fun k => V + 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 (V + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        hψ.tendsto_atTop)
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => (hHt (ψ k)).le


/-! ### Complementary slackness and the bounds on `H` -/

/-- `T_i = ∑_s s_i F_s`. -/
noncomputable def Tj (F : (ι → Bool) → Matrix d d ℂ) (i : ι) : Matrix d d ℂ :=
  ∑ s, ((sgn (s i) : ℝ) : ℂ) • F s

omit S in
lemma Tj_herm {F : (ι → Bool) → Matrix d d ℂ} (hF : IsPOVM F) (i : ι) : (Tj F i).IsHermitian := by
  unfold Tj IsHermitian
  rw [conjTranspose_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [conjTranspose_smul, (hF.1 s).isHermitian.eq, Complex.star_def, Complex.conj_ofReal]

omit S in
/-- `T_i^* T_i ⪯ I`. -/
lemma Tj_contr {F : (ι → Bool) → Matrix d d ℂ} (hF : IsPOVM F) (i : ι) :
    (1 - (Tj F i)ᴴ * Tj F i).PosSemidef := by
  classical
  set G : Matrix d d ℂ := ∑ s, if s i then F s else 0
  set Gc : Matrix d d ℂ := ∑ s, if s i then 0 else F s
  have hG : G.PosSemidef := posSemidef_sum _ fun s _ => by
    split_ifs
    · exact hF.1 s
    · exact PosSemidef.zero
  have hGc : Gc.PosSemidef := posSemidef_sum _ fun s _ => by
    split_ifs
    · exact PosSemidef.zero
    · exact hF.1 s
  have hsum : G + Gc = 1 := by
    rw [← hF.2, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have hT : Tj F i = G - Gc := by
    unfold Tj
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    cases s i <;> simp [sgn]
  have hGc' : Gc = 1 - G := by rw [← hsum]; abel
  have h1 : ((1 : ℝ) : ℂ) • 1 - G = Gc := by rw [hGc']; simp
  have hsq := Spec.sq_le_smul hG.isHermitian hG (c := 1) (by rw [h1]; exact hGc)
  have e : 1 - (Tj F i)ᴴ * Tj F i = (4 : ℂ) • (((1 : ℝ) : ℂ) • G - G * G) := by
    rw [(Tj_herm hF i).eq, hT, hGc']
    simp only [Complex.ofReal_one, one_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one]
    module
  rw [e]
  exact hsq.smul (by norm_num)

lemma nsq_le_of_contr {T : Matrix d d ℂ} (hT : (1 - Tᴴ * T).PosSemidef) (v : d → ℂ) :
    nsq (T *ᵥ v) ≤ nsq v := by
  have h1 := re_qf_nonneg hT v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, ← nsq_eq_re] at h1
  have h2 := congrArg Complex.re (nsq_mulVec' T v)
  rw [Complex.ofReal_re] at h2
  linarith

/-- `‖T‖₂² ≤ D` for a contraction. -/
lemma hs_le_card_of_contr {T : Matrix d d ℂ} (hT : (1 - Tᴴ * T).PosSemidef) :
    hs T ≤ Fintype.card d := by
  have := (Complex.nonneg_iff.mp hT.trace_nonneg).1
  rw [trace_sub, trace_one, Complex.sub_re, Complex.natCast_re] at this
  rw [hs_eq_trace_re]; linarith

/-- `hs M = ∑_k ‖M b_k‖²` for the atoms of `F = ∑_k b_k b_k^*`. -/
lemma re_trace_gram (M : Matrix d d ℂ) (b : d → d → ℂ) :
    (Mᴴ * M * ∑ k, vecMulVec (b k) (star (b k))).trace.re = ∑ k, nsq (M *ᵥ b k) := by
  rw [trace_mul_gram, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← nsq_mulVec', Complex.ofReal_re]

section Slack

variable {F : (ι → Bool) → Matrix d d ℂ} (hF : IsPOVM F) {H : Matrix d d ℂ}
  (hHs : ∀ s, (H - S.As s).PosSemidef) (hHt : tauR H ≤ S.value F)
  {b : (ι → Bool) → d → d → ℂ} (hb : ∀ s, F s = ∑ k, vecMulVec (b s k) (star (b s k)))

include hF hHs hHt hb in
/-- **Complementary slackness**: `(H − A_s) b = 0` for every atom `b b^*` of `F_s`. -/
lemma slack [Nonempty d] (s : ι → Bool) (k : d) : (H - S.As s) *ᵥ b s k = 0 := by
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ t, ((H - S.As t) * F t).trace.re ≤ 0 := by
    have e : ∑ t, ((H - S.As t) * F t).trace.re =
        H.trace.re - ∑ t, (F t * S.As t).trace.re := by
      simp only [Matrix.sub_mul, trace_sub, Complex.sub_re, Finset.sum_sub_distrib]
      congr 1
      · rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, hF.2, Matrix.mul_one]
      · exact sum_congr rfl fun t _ => by rw [Matrix.trace_mul_comm]
    rw [e]
    have : H.trace.re ≤ ∑ t, (F t * S.As t).trace.re := by
      have h := hHt
      simp only [tauR, value] at h
      rw [← Finset.sum_div, div_le_div_iff_of_pos_right hD] at h
      exact h
    linarith
  have hnn : ∀ t, 0 ≤ ((H - S.As t) * F t).trace.re := fun t =>
    trace_mul_nonneg (hHs t) (hF.1 t)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hnn t).mp
    (le_antisymm hsum (sum_nonneg fun t _ => hnn t)) s (mem_univ s)
  rw [hb s, trace_mul_gram, Complex.re_sum] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => re_qf_nonneg (hHs s) (b s j)).mp h0 k
    (mem_univ k)
  exact psd_mulVec_eq_zero (hHs s) h1

include hF hHs hHt hb in
lemma H_mulVec_atom [Nonempty d] (s : ι → Bool) (k : d) :
    H *ᵥ b s k = S.As s *ᵥ b s k := by
  have := S.slack hF hHs hHt hb s k
  rwa [sub_mulVec, sub_eq_zero] at this

include hF hHs hHt hb in
lemma H_mul_F [Nonempty d] (s : ι → Bool) : H * F s = S.As s * F s := by
  rw [hb s, Matrix.mul_sum, Matrix.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_vecMulVec, mul_vecMulVec, S.H_mulVec_atom hF hHs hHt hb]

include hF hHs hHt hb in
/-- `H = ∑_s A_s F_s`. -/
lemma H_eq [Nonempty d] : H = ∑ s, S.As s * F s := by
  conv_lhs => rw [← Matrix.mul_one H, ← hF.2, Matrix.mul_sum]
  exact sum_congr rfl fun s _ => S.H_mul_F hF hHs hHt hb s

include hHs in
/-- `H ⪰ 0`, from the two opposite strings. -/
lemma H_psd : H.PosSemidef := by
  set s₀ : ι → Bool := fun _ => true
  have h := (hHs s₀).add (hHs (flipS s₀))
  rw [S.As_flip, sub_neg_eq_add, show H - S.As s₀ + (H + S.As s₀) = (2 : ℂ) • H by
    rw [two_smul]; abel] at h
  have := h.smul (show (0 : ℂ) ≤ 1 / 2 by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rwa [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this

include hF hHs hHt hb in
/-- `H = E_i B_i T_i`. -/
lemma H_eq_BT [Nonempty d] : H = ∑ i, (S.ν i : ℂ) • (S.B i * Tj F i) := by
  rw [S.H_eq hF hHs hHt hb]
  simp only [As, Tj, Finset.sum_mul, Matrix.mul_sum, Finset.smul_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
  push_cast; ring_nf

include hF hHs hHt hb in
/-- `H ⪯ I`. -/
lemma H_le_one [Nonempty d] (hH : H.IsHermitian) : (1 - H).PosSemidef := by
  refine psd_of_re_nonneg (isHermitian_one.sub hH) fun v => ?_
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, ← nsq_eq_re]
  rw [S.H_eq_BT hF hHs hHt hb]
  simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul, ← mulVec_mulVec]
  have hle : ∀ i, (star v ⬝ᵥ (S.B i *ᵥ (Tj F i *ᵥ v))).re ≤ nsq v := fun i => by
    have e : star v ⬝ᵥ (S.B i *ᵥ (Tj F i *ᵥ v)) = ip (S.B i *ᵥ v) (Tj F i *ᵥ v) := by
      rw [ip, star_mulVec, ← dotProduct_mulVec, S.Bstar]
    rw [e]
    have h1 := normSq_ip_le (S.B i *ᵥ v) (Tj F i *ᵥ v)
    rw [S.nsq_B] at h1
    have h2 := nsq_le_of_contr (Tj_contr hF i) v
    have h3 : Complex.normSq (ip (S.B i *ᵥ v) (Tj F i *ᵥ v)) ≤ nsq v * nsq v :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (nsq_nonneg v))
    have h4 := Complex.re_le_norm (ip (S.B i *ᵥ v) (Tj F i *ᵥ v))
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq] at h4
    calc _ ≤ _ := h4
      _ ≤ √(nsq v * nsq v) := Real.sqrt_le_sqrt h3
      _ = nsq v := Real.sqrt_mul_self (nsq_nonneg v)
  have hfin : ∑ i, S.ν i * (star v ⬝ᵥ (S.B i *ᵥ (Tj F i *ᵥ v))).re ≤ nsq v :=
    calc ∑ i, S.ν i * (star v ⬝ᵥ (S.B i *ᵥ (Tj F i *ᵥ v))).re ≤ ∑ i, S.ν i * nsq v :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (S.ν_nonneg i)
      _ = nsq v := by rw [← Finset.sum_mul, S.ν_sum, one_mul]
  linarith


omit S in
include hF hb in
/-- `‖M‖₂² = ∑_{s,k} ‖M b_{sk}‖²`. -/
lemma hs_eq_atoms (M : Matrix d d ℂ) : hs M = ∑ s, ∑ k, nsq (M *ᵥ b s k) := by
  rw [hs_eq_trace_re]
  conv_lhs => rw [← Matrix.mul_one (Mᴴ * M), ← hF.2, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [hb s, re_trace_gram]

include hF hHs hHt hb in
lemma comm_atom [Nonempty d] (i : ι) (s : ι → Bool) (k : d) :
    (H * S.B i - S.B i * H) *ᵥ b s k =
      (H - S.As s) *ᵥ (S.B i *ᵥ b s k) + (S.As s * S.B i - S.B i * S.As s) *ᵥ b s k := by
  simp only [sub_mulVec, ← mulVec_mulVec]
  rw [S.H_mulVec_atom hF hHs hHt hb s k]
  abel

lemma gram_conj (B : Matrix d d ℂ) (hB : Bᴴ = B) (c : d → d → ℂ) :
    ∑ k, vecMulVec (B *ᵥ c k) (star (B *ᵥ c k)) = B * (∑ k, vecMulVec (c k) (star (c k))) * B := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec, hB]

include hF hHs hHt hb in
lemma sum_nsq_X_le [Nonempty d] (hH : H.IsHermitian) (i : ι) (s : ι → Bool) :
    ∑ k, nsq ((H - S.As s) *ᵥ (S.B i *ᵥ b s k)) ≤
      2 * ((H - S.As s) * (S.B i * F s * S.B i)).trace.re := by
  set X := H - S.As s
  have hX : X.IsHermitian := hH.sub (S.As_herm s)
  have h2 : (((2 : ℝ) : ℂ) • 1 - X).PosSemidef := by
    have := (S.H_le_one hF hHs hHt hb hH).add (S.one_add_As_psd s)
    convert this using 1
    simp only [X]; push_cast; rw [two_smul]; abel
  have hsq := Spec.sq_le_smul hX (hHs s) h2
  have hM : (S.B i * F s * S.B i).PosSemidef := by
    have := (hF.1 s).mul_mul_conjTranspose_same (S.B i)
    rwa [S.Bstar] at this
  have e1 : ∑ k, nsq (X *ᵥ (S.B i *ᵥ b s k)) = (X * X * (S.B i * F s * S.B i)).trace.re := by
    rw [hb s, ← gram_conj _ (S.Bstar i)]
    have := re_trace_gram X (fun k => S.B i *ᵥ b s k)
    rw [hX.eq] at this
    exact this.symm
  rw [e1]
  have := re_trace_mul_mono' hM hsq
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at this
  exact this

lemma nsq_wsum_le (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (y : ι → d → ℂ) :
    nsq (∑ j, (w j : ℂ) • y j) ≤ ∑ j, w j * nsq (y j) := by
  unfold nsq
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j a => w j * Complex.normSq (y j a))]
  exact sum_le_sum fun a _ => normSq_wsum_le w hw hw1 (fun j => y j a)

lemma nsq_real_smul_sgn (b : Bool) (x : d → ℂ) : nsq (((sgn b : ℝ) : ℂ) • x) = nsq x := by
  unfold nsq
  refine sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal, sgn_sq, one_mul]

include hF hb in
lemma sum_nsq_Y_le (i : ι) :
    ∑ s, ∑ k, nsq ((S.As s * S.B i - S.B i * S.As s) *ᵥ b s k) ≤
      ∑ j, S.ν j * hs (S.B j * S.B i - S.B i * S.B j) := by
  have e : ∀ s k, (S.As s * S.B i - S.B i * S.As s) *ᵥ b s k =
      ∑ j, (S.ν j : ℂ) • (((sgn (s j) : ℝ) : ℂ) • ((S.B j * S.B i - S.B i * S.B j) *ᵥ b s k)) :=
    fun s k => by
      simp only [As, Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, sum_mulVec,
        Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_mulVec, smul_smul]
      refine sum_congr rfl fun j _ => ?_
      simp only [Complex.ofReal_mul]
  calc ∑ s, ∑ k, nsq ((S.As s * S.B i - S.B i * S.As s) *ᵥ b s k)
      ≤ ∑ s, ∑ k, ∑ j, S.ν j * nsq ((S.B j * S.B i - S.B i * S.B j) *ᵥ b s k) := by
        refine sum_le_sum fun s _ => sum_le_sum fun k _ => ?_
        rw [e]
        refine (nsq_wsum_le S.ν S.ν_nonneg S.ν_sum _).trans (le_of_eq ?_)
        simp only [nsq_real_smul_sgn]
    _ = ∑ j, S.ν j * hs (S.B j * S.B i - S.B i * S.B j) := by
        have h : ∀ j, S.ν j * hs (S.B j * S.B i - S.B i * S.B j) =
            ∑ s, ∑ k, S.ν j * nsq ((S.B j * S.B i - S.B i * S.B j) *ᵥ b s k) := fun j => by
          rw [hs_eq_atoms hF hb (S.B j * S.B i - S.B i * S.B j), Finset.mul_sum]
          simp only [Finset.mul_sum]
        simp only [h]
        rw [eq_comm, Finset.sum_comm]
        refine sum_congr rfl fun s _ => ?_
        exact Finset.sum_comm

include hF hHs hHt hb in
lemma sum_trace_X [Nonempty d] (i : ι) :
    ∑ s, ((H - S.As s) * (S.B i * F s * S.B i)).trace =
      ∑ j, (S.ν j : ℂ) * ((S.B j - S.B i * S.B j * S.B i) * Tj F j).trace := by
  have h1 : ∑ s, (H * (S.B i * F s * S.B i)).trace = ∑ s, (S.As s * F s).trace := by
    rw [← trace_sum, ← Matrix.mul_sum, ← Finset.sum_mul, ← Matrix.mul_sum, hF.2, Matrix.mul_one,
      S.B_sq, Matrix.mul_one, ← trace_sum, ← S.H_eq hF hHs hHt hb]
  simp only [Matrix.sub_mul, trace_sub, Finset.sum_sub_distrib, h1]
  simp only [As, Tj, Finset.sum_mul, trace_sum, smul_mul, trace_smul,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
  have hc : (S.B j * (S.B i * F s * S.B i)).trace = (S.B i * S.B j * S.B i * F s).trace :=
    calc (S.B j * (S.B i * F s * S.B i)).trace = ((S.B j * (S.B i * F s)) * S.B i).trace := by
          simp only [Matrix.mul_assoc]
      _ = (S.B i * (S.B j * (S.B i * F s))).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hc]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

lemma hs_le_of_unitary {B : Matrix d d ℂ} (hB : Bᴴ * B = 1) (X : Matrix d d ℂ) :
    hs (B * X) ≤ hs X := hs_mul_left_le (by rw [hB, sub_self]; exact PosSemidef.zero) X

include hF hHs hHt hb in
lemma re_trace_X_le [Nonempty d] (i : ι) :
    ∑ s, ((H - S.As s) * (S.B i * F s * S.B i)).trace.re ≤
      ∑ j, S.ν j * (√(hs (S.B i * S.B j - S.B j * S.B i)) * √(Fintype.card d)) := by
  rw [← Complex.re_sum, S.sum_trace_X hF hHs hHt hb i, Complex.re_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (S.ν_nonneg j)
  have hV : (S.B j - S.B i * S.B j * S.B i)ᴴ = S.B j - S.B i * S.B j * S.B i := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, S.Bstar, S.Bstar,
      Matrix.mul_assoc]
  have hcs := abs_re_inner_le (κ := Unit) (fun _ => S.B j - S.B i * S.B j * S.B i)
    (fun _ => Tj F j)
  simp only [Finset.univ_unique, Finset.sum_singleton, hV, lhs] at hcs
  refine (le_abs_self _).trans (hcs.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)))
  · refine Real.sqrt_le_sqrt ?_
    have e : S.B j - S.B i * S.B j * S.B i = S.B i * (S.B i * S.B j - S.B j * S.B i) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, S.B_sq, Matrix.one_mul, Matrix.mul_assoc]
    rw [e]
    exact hs_le_of_unitary (by rw [S.Bstar, S.B_sq]) _
  · exact Real.sqrt_le_sqrt (hs_le_card_of_contr (Tj_contr hF j))

include hF hHs hHt hb in
/-- The commutator of `H` with one `B_i`. -/
lemma hs_comm_H_le [Nonempty d] (hH : H.IsHermitian) (i : ι) :
    hs (H * S.B i - S.B i * H) ≤
      4 * ∑ j, S.ν j * (√(hs (S.B i * S.B j - S.B j * S.B i)) * √(Fintype.card d)) +
      2 * ∑ j, S.ν j * hs (S.B i * S.B j - S.B j * S.B i) := by
  have hY := S.sum_nsq_Y_le hF hb i
  have hsym : ∀ j, hs (S.B j * S.B i - S.B i * S.B j) = hs (S.B i * S.B j - S.B j * S.B i) :=
    fun j => by rw [← hs_neg, neg_sub]
  simp only [hsym] at hY
  rw [hs_eq_atoms hF hb]
  calc ∑ s, ∑ k, nsq ((H * S.B i - S.B i * H) *ᵥ b s k)
      ≤ ∑ s, ∑ k, (2 * nsq ((H - S.As s) *ᵥ (S.B i *ᵥ b s k)) +
          2 * nsq ((S.As s * S.B i - S.B i * S.As s) *ᵥ b s k)) := by
        refine sum_le_sum fun s _ => sum_le_sum fun k _ => ?_
        rw [S.comm_atom hF hHs hHt hb i s k]
        exact nsq_add_le _ _
    _ = 2 * ∑ s, ∑ k, nsq ((H - S.As s) *ᵥ (S.B i *ᵥ b s k)) +
          2 * ∑ s, ∑ k, nsq ((S.As s * S.B i - S.B i * S.As s) *ᵥ b s k) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * ∑ s, 2 * ((H - S.As s) * (S.B i * F s * S.B i)).trace.re +
          2 * ∑ j, S.ν j * hs (S.B i * S.B j - S.B j * S.B i) := by
        gcongr with s
        exact S.sum_nsq_X_le hF hHs hHt hb hH i s
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        have := S.re_trace_X_le hF hHs hHt hb i
        nlinarith

end Slack

/-- **The dual witness** (Section 3): an optimal POVM `F` and a Hermitian `H` with
`0 ⪯ H ⪯ I`, `H ⪰ A_s` for every `s`, `τH ≤ ∑_s τ(F_s A_s)`, and
`E_i ‖[H, B_i]‖² ≤ D (4√ε + 2ε)`, i.e. `𝓔(H) ≤ √ε + ε/2`. -/
theorem exists_witness [Nonempty d] {ε : ℝ}
    (hε : ∑ i, ∑ j, S.ν i * S.ν j *
      (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d) ≤ ε) :
    ∃ (F : (ι → Bool) → Matrix d d ℂ) (H : Matrix d d ℂ), IsPOVM F ∧
      (∀ G, IsPOVM G → S.value G ≤ S.value F) ∧ H.IsHermitian ∧ H.PosSemidef ∧
      (1 - H).PosSemidef ∧ (∀ s, (H - S.As s).PosSemidef) ∧ tauR H ≤ S.value F ∧
      ∑ i, S.ν i * hs (H * S.B i - S.B i * H) ≤
        Fintype.card d * (4 * √ε + 2 * ε) := by
  obtain ⟨F, hF, hopt⟩ := S.exists_opt
  have hV0 : 0 ≤ S.value F := by
    have := hopt _ (halfPOVM_isPOVM (d := d) (fun _ => true))
    rwa [S.halfPOVM_value] at this
  obtain ⟨H, hH, hHs, hHt⟩ := S.exists_dual hopt hV0
  choose b hb using fun s => psd_gram (hF.1 s)
  refine ⟨F, H, hF, hopt, hH, S.H_psd hHs, S.H_le_one hF hHs hHt hb hH, hHs, hHt, ?_⟩
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  set h : ι → ι → ℝ := fun i j => hs (S.B i * S.B j - S.B j * S.B i)
  have hhn : ∀ i j, 0 ≤ h i j := fun i j => hs_nonneg _
  have hsum : ∑ i, ∑ j, S.ν i * S.ν j * h i j ≤ Fintype.card d * ε := by
    have e : ∑ i, ∑ j, S.ν i * S.ν j * (h i j / Fintype.card d) =
        (∑ i, ∑ j, S.ν i * S.ν j * h i j) / Fintype.card d := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun i _ => by rw [Finset.sum_div]; exact sum_congr rfl fun j _ => by ring
    rw [e, div_le_iff₀ hD] at hε
    linarith
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ ∑ i, ∑ j, S.ν i * S.ν j * h i j := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (S.ν_nonneg i) (S.ν_nonneg j)) (hhn i j)
    nlinarith
  -- Jensen for the square root over pairs
  have hjen : ∑ i, ∑ j, S.ν i * S.ν j * √(h i j) ≤ √(∑ i, ∑ j, S.ν i * S.ν j * h i j) := by
    have := wsum_sqrt_le (κ := ι × ι) (fun p => S.ν p.1 * S.ν p.2) (fun p => h p.1 p.2)
      (fun p => mul_nonneg (S.ν_nonneg _) (S.ν_nonneg _))
      (by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, S.ν_sum, mul_one])
      (fun p => hhn _ _)
    simpa only [Fintype.sum_prod_type] using this
  calc ∑ i, S.ν i * hs (H * S.B i - S.B i * H)
      ≤ ∑ i, S.ν i * (4 * ∑ j, S.ν j * (√(h i j) * √(Fintype.card d)) +
          2 * ∑ j, S.ν j * h i j) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (S.hs_comm_H_le hF hHs hHt hb hH i) (S.ν_nonneg i)
    _ = 4 * √(Fintype.card d) * (∑ i, ∑ j, S.ν i * S.ν j * √(h i j)) +
          2 * ∑ i, ∑ j, S.ν i * S.ν j * h i j := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1 <;> refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ ≤ 4 * √(Fintype.card d) * √(Fintype.card d * ε) + 2 * (Fintype.card d * ε) := by
        gcongr
        exact hjen.trans (Real.sqrt_le_sqrt hsum)
    _ = Fintype.card d * (4 * √ε + 2 * ε) := by
        rw [Real.sqrt_mul hD.le, ← mul_assoc, mul_assoc 4, Real.mul_self_sqrt hD.le]
        ring

end Setup

end Papers.LowTotalDegree.Joint
