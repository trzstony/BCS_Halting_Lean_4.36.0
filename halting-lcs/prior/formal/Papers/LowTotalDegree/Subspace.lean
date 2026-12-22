module

public import Papers.LowTotalDegree.Ambient
import Mathlib.Tactic

/-!
# The check on the cut subspace (`label-free-final`, Section 4)

Source: revised `label-free-final.tex`, Section 4.

The subspace is the range of an isometry `V : ℂ^n → ℂ^D` (`V^*V = I`, `P = VV^*`). Matrices on
the subspace are embedded by `X ↦ V X V^*`; a list `W` on the subspace has energy
`e(W) = 𝓔(V W V^*)/p`, `p = n/D`. The check uses `Π_{if} = (I + f B_i)/2` and
`Z_{if} = V^* Π_{if} V`.

## Main results

* `Setup.sqrt_energy_check_le` — **`(eq:energy)`** in the form
  `√e(𝓜𝓜 W) ≤ √((1 − 1/A) e(W) + ζ/(Ap) + √(ε/(2p))) + 2√β`.
* `Setup.sqrt_energy_Z_le` — the Kraus list of `𝓓` has `√e(Z) ≤ 2√β + √(ε/(8p))`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ### Admissible lists -/

section AdmLists

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma psd_of_sub_le {X Y : Matrix m m ℂ} (hXY : (Y - X).PosSemidef) (hY : (1 - Y).PosSemidef) :
    (1 - X).PosSemidef := by
  have := hY.add hXY
  rwa [show 1 - Y + (Y - X) = 1 - X by abel] at this

/-- Products of admissible lists are admissible. -/
lemma Setup.Adm.prod {κ κ' : Type*} [Fintype κ] [Fintype κ'] {K : κ' → Matrix m m ℂ}
    {W : κ → Matrix m m ℂ} (hK : Setup.Adm K) (hW : Setup.Adm W) :
    Setup.Adm (fun p : κ' × κ => K p.1 * W p.2) := by
  constructor
  · -- `∑ W^* (∑ K^*K) W ⪯ ∑ W^* W ⪯ I`
    have e : ∑ p : κ' × κ, (K p.1 * W p.2)ᴴ * (K p.1 * W p.2) =
        ∑ a, (W a)ᴴ * (∑ l, (K l)ᴴ * K l) * W a := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun l _ => ?_
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e]
    refine psd_of_sub_le ?_ hW.1
    rw [← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun a _ => ?_
    have := hK.1.mul_mul_conjTranspose_same (W a)ᴴ
    simpa [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_conjTranspose] using this
  · have e : ∑ p : κ' × κ, (K p.1 * W p.2) * (K p.1 * W p.2)ᴴ =
        ∑ l, K l * (∑ a, W a * (W a)ᴴ) * (K l)ᴴ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e]
    refine psd_of_sub_le ?_ hK.2
    rw [← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun l _ => ?_
    have := hW.2.mul_mul_conjTranspose_same (K l)
    simpa [Matrix.mul_sub, Matrix.sub_mul] using this

/-- A single matrix `X` with `X^*X, XX^* ⪯ I`. -/
lemma adm_single {X : Matrix m m ℂ} (h1 : (1 - Xᴴ * X).PosSemidef)
    (h2 : (1 - X * Xᴴ).PosSemidef) : Setup.Adm (fun _ : Unit => X) := by
  constructor <;> simpa

end AdmLists

namespace Setup

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] (S : Setup d ι)

/-! ### Reindexing the energy -/

lemma energy_congr {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ ≃ κ')
    (W : κ' → Matrix d d ℂ) : S.energy (fun a => W (e a)) = S.energy W := by
  simp only [energy, lhs]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 2
  exact Equiv.sum_comp e (fun a => hs (S.B i * W a - W a * S.B i))

lemma energy_unit_left {κ : Type*} [Fintype κ] (W : Unit × κ → Matrix d d ℂ) :
    S.energy W = S.energy (fun a => W ((), a)) :=
  (S.energy_congr (Equiv.punitProd κ).symm W).symm

lemma energy_unit_right {κ : Type*} [Fintype κ] (W : κ × Unit → Matrix d d ℂ) :
    S.energy W = S.energy (fun a => W (a, ())) :=
  (S.energy_congr (Equiv.prodPUnit κ).symm W).symm

/-! ### The projections `Π_{if}` -/

/-- `Π_{if} = (I + f B_i)/2`. -/
noncomputable def Pj (i : ι) (f : Bool) : Matrix d d ℂ :=
  (1 / 2 : ℂ) • (1 + ((sgn f : ℝ) : ℂ) • S.B i)

lemma Pj_herm (i : ι) (f : Bool) : (S.Pj i f)ᴴ = S.Pj i f := by
  unfold Pj
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, S.Bstar]
  simp [Complex.conj_ofReal]

lemma sgn_sq' (f : Bool) : ((sgn f : ℝ) : ℂ) * ((sgn f : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, sgn_sq, Complex.ofReal_one]

lemma Pj_mul_self (i : ι) (f : Bool) : S.Pj i f * S.Pj i f = S.Pj i f := by
  unfold Pj
  rw [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, S.B_sq, sgn_sq', one_smul]
  rw [show (1 / 2 : ℂ) * (1 / 2) = (1 / 2) * (1 / 2) from rfl]
  have : (1 : Matrix d d ℂ) + ((sgn f : ℝ) : ℂ) • S.B i + (((sgn f : ℝ) : ℂ) • S.B i + 1) =
      (2 : ℂ) • (1 + ((sgn f : ℝ) : ℂ) • S.B i) := by
    rw [two_smul]; abel
  rw [this, smul_smul]
  norm_num

lemma Pj_psd (i : ι) (f : Bool) : (S.Pj i f).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (S.Pj i f)
  rwa [S.Pj_herm, S.Pj_mul_self] at this

lemma sum_Pj (i : ι) : ∑ f, S.Pj i f = 1 := by
  simp only [Fintype.sum_bool, Pj, sgn]
  rw [← smul_add]
  simp only [ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_one, one_smul,
    Complex.ofReal_neg, neg_smul]
  rw [show (1 : Matrix d d ℂ) + S.B i + (1 + -S.B i) = (2 : ℂ) • 1 by rw [two_smul]; abel,
    smul_smul]
  norm_num

lemma one_sub_Pj (i : ι) (f : Bool) : 1 - S.Pj i f = S.Pj i (!f) := by
  rw [← S.sum_Pj i, Fintype.sum_bool]
  cases f <;> simp

lemma Pj_contr (i : ι) (f : Bool) : (1 - (S.Pj i f)ᴴ * S.Pj i f).PosSemidef := by
  rw [S.Pj_herm, S.Pj_mul_self, S.one_sub_Pj]; exact S.Pj_psd i _

/-- `[B_j, Π_{if}] = (f/2) [B_j, B_i]`. -/
lemma cm_Pj (j i : ι) (f : Bool) :
    S.cm j (S.Pj i f) = (((sgn f / 2 : ℝ)) : ℂ) • (S.B j * S.B i - S.B i * S.B j) := by
  simp only [cm, Pj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, smul_add, smul_sub, smul_smul]
  push_cast
  ring_nf
  abel

lemma sum_hs_cm_Pj (j i : ι) :
    ∑ f, hs (S.cm j (S.Pj i f)) = hs (S.B j * S.B i - S.B i * S.B j) / 2 := by
  simp only [cm_Pj, hs_real_smul, Fintype.sum_bool, sgn]
  norm_num
  ring

/-- `‖Π B‖ ≤ 1` on both sides. -/
lemma PjB_contr_left (i j : ι) (f : Bool) :
    (1 - (S.Pj i f * S.B j)ᴴ * (S.Pj i f * S.B j)).PosSemidef := by
  rw [conjTranspose_mul, S.Bstar, S.Pj_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (S.Pj i f),
    S.Pj_mul_self]
  have := (S.Pj_psd i (!f)).mul_mul_conjTranspose_same (S.B j)
  rw [← S.one_sub_Pj, S.Bstar, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, S.B_sq] at this
  simpa [Matrix.mul_assoc] using this

lemma PjB_contr_right (i j : ι) (f : Bool) :
    (1 - (S.Pj i f * S.B j) * (S.Pj i f * S.B j)ᴴ).PosSemidef := by
  rw [conjTranspose_mul, S.Bstar, S.Pj_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (S.B j),
    S.B_sq, Matrix.one_mul, S.Pj_mul_self, S.one_sub_Pj]
  exact S.Pj_psd i _

/-- `∑_f Π_f X Π_f = (X + B X B)/2`. -/
lemma sum_Pj_conj (i : ι) (X : Matrix d d ℂ) :
    ∑ f, S.Pj i f * X * S.Pj i f = (1 / 2 : ℂ) • (X + S.B i * X * S.B i) := by
  simp only [Fintype.sum_bool, Pj, sgn, ite_true, Bool.false_eq_true, ite_false,
    Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_smul]
  module


/-! ### Sandwiched lists -/

/-- `(x, a) ↦ √c_x Q_x W_a Q_x` is admissible when `∑ c_x Q_x² ⪯ I` and `Q_x² ⪯ I`. -/
lemma adm_sandwich {m : Type*} [Fintype m] [DecidableEq m] {X κ : Type*} [Fintype X]
    [Fintype κ] (c : X → ℝ) (hc : ∀ x, 0 ≤ c x) (Q : X → Matrix m m ℂ)
    (hQh : ∀ x, (Q x)ᴴ = Q x) (hQ1 : ∀ x, (1 - Q x * Q x).PosSemidef)
    (hQs : (1 - ∑ x, (c x : ℂ) • (Q x * Q x)).PosSemidef) {W : κ → Matrix m m ℂ} (hW : Adm W) :
    Adm (fun p : X × κ => ((√(c p.1) : ℝ) : ℂ) • (Q p.1 * W p.2 * Q p.1)) := by
  have hsc : ∀ x, ((√(c x) : ℝ) : ℂ) * ((√(c x) : ℝ) : ℂ) = (c x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc x)]
  have hcs : ∀ x, star ((√(c x) : ℝ) : ℂ) = ((√(c x) : ℝ) : ℂ) := fun x => Complex.conj_ofReal _
  constructor
  · have e : ∑ p : X × κ, (((√(c p.1) : ℝ) : ℂ) • (Q p.1 * W p.2 * Q p.1))ᴴ *
        (((√(c p.1) : ℝ) : ℂ) • (Q p.1 * W p.2 * Q p.1)) =
        ∑ x, (c x : ℂ) • (Q x * (∑ a, (W a)ᴴ * (Q x * Q x) * W a) * Q x) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hQh, hcs, smul_mul_smul_comm,
        hsc]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine psd_of_sub_le ?_ hQs
    rw [← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun x _ => ?_
    rw [← smul_sub]
    refine PosSemidef.smul ?_ (by exact_mod_cast hc x)
    -- `Q (∑ W^* Q² W) Q ⪯ Q Q`
    have h1 : (1 - ∑ a, (W a)ᴴ * (Q x * Q x) * W a).PosSemidef := by
      refine psd_of_sub_le ?_ hW.1
      rw [← Finset.sum_sub_distrib]
      refine posSemidef_sum _ fun a _ => ?_
      have := (hQ1 x).mul_mul_conjTranspose_same (W a)ᴴ
      simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using this
    have := h1.mul_mul_conjTranspose_same (Q x)
    simpa [Matrix.mul_sub, Matrix.sub_mul, hQh, Matrix.mul_assoc] using this
  · have e : ∑ p : X × κ, (((√(c p.1) : ℝ) : ℂ) • (Q p.1 * W p.2 * Q p.1)) *
        (((√(c p.1) : ℝ) : ℂ) • (Q p.1 * W p.2 * Q p.1))ᴴ =
        ∑ x, (c x : ℂ) • (Q x * (∑ a, W a * (Q x * Q x) * (W a)ᴴ) * Q x) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hQh, hcs, smul_mul_smul_comm,
        hsc]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine psd_of_sub_le ?_ hQs
    rw [← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun x _ => ?_
    rw [← smul_sub]
    refine PosSemidef.smul ?_ (by exact_mod_cast hc x)
    have h1 : (1 - ∑ a, W a * (Q x * Q x) * (W a)ᴴ).PosSemidef := by
      refine psd_of_sub_le ?_ hW.2
      rw [← Finset.sum_sub_distrib]
      refine posSemidef_sum _ fun a _ => ?_
      have := (hQ1 x).mul_mul_conjTranspose_same (W a)
      simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using this
    have := h1.mul_mul_conjTranspose_same (Q x)
    simpa [Matrix.mul_sub, Matrix.sub_mul, hQh, Matrix.mul_assoc] using this

/-! ### The check on ambient lists -/

/-- `L` is self-adjoint for the trace pairing. -/
lemma trace_L_adj (X Z : Matrix d d ℂ) : (Xᴴ * S.L Z).trace = ((S.L X)ᴴ * Z).trace := by
  have hU : (Xᴴ * S.U Z).trace = ((S.U X)ᴴ * Z).trace := by
    simp only [U_apply, conjTranspose_sum, conjTranspose_smul, Matrix.mul_sum, Matrix.sum_mul,
      trace_sum, Matrix.mul_smul, Matrix.smul_mul, trace_smul, conjTranspose_mul, S.Bstar,
      Complex.star_def, Complex.conj_ofReal]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [L_apply, Matrix.mul_smul, conjTranspose_smul, Matrix.smul_mul, trace_smul,
    Matrix.mul_sub, Matrix.sub_mul, trace_sub, conjTranspose_sub, hU]
  congr 1
  norm_num [Complex.ext_iff]

/-- The ambient check list `(CW)_{(i,f),a} = √ν_i Π_{if} W_a Π_{if}`. -/
noncomputable def CW {κ : Type*} (W : κ → Matrix d d ℂ) : (ι × Bool) × κ → Matrix d d ℂ :=
  fun p => ((√(S.ν p.1.1) : ℝ) : ℂ) • (S.Pj p.1.1 p.1.2 * W p.2 * S.Pj p.1.1 p.1.2)

lemma adm_CW {κ : Type*} [Fintype κ] {W : κ → Matrix d d ℂ} (hW : Adm W) : Adm (S.CW W) := by
  refine adm_sandwich (fun x : ι × Bool => S.ν x.1) (fun x => S.ν_nonneg _)
    (fun x => S.Pj x.1 x.2) (fun x => S.Pj_herm _ _) (fun x => ?_) ?_ hW
  · rw [S.Pj_mul_self, S.one_sub_Pj]; exact S.Pj_psd _ _
  · have : ∑ x : ι × Bool, (S.ν x.1 : ℂ) • (S.Pj x.1 x.2 * S.Pj x.1 x.2) = 1 := by
      simp only [S.Pj_mul_self, Fintype.sum_prod_type, ← Finset.smul_sum, S.sum_Pj]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, S.ν_sum, Complex.ofReal_one, one_smul]
    rw [this, sub_self]; exact PosSemidef.zero

/-- `J(X) = E_i ∑_f Π X Π = X − L X`. -/
lemma sum_nu_Pj_conj (X : Matrix d d ℂ) :
    ∑ i, (S.ν i : ℂ) • ∑ f, S.Pj i f * X * S.Pj i f = X - S.L X := by
  simp only [S.sum_Pj_conj, smul_smul, L_apply, U_apply]
  have h1 : ∑ i, ((S.ν i : ℂ) * (1 / 2)) • (X + S.B i * X * S.B i) =
      (1 / 2 : ℂ) • (∑ i, (S.ν i : ℂ) • X + ∑ i, (S.ν i : ℂ) • (S.B i * X * S.B i)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_add, smul_smul, mul_comm]
  rw [h1, ← Finset.sum_smul, ← Complex.ofReal_sum, S.ν_sum, Complex.ofReal_one, one_smul]
  module

/-- `⟨CK, CX⟩ = ⟨K, J X⟩` entrywise. -/
lemma sum_trace_C (K X : Matrix d d ℂ) :
    ∑ i, ∑ f, ((((√(S.ν i) : ℝ) : ℂ) • (S.Pj i f * K * S.Pj i f))ᴴ *
      (((√(S.ν i) : ℝ) : ℂ) • (S.Pj i f * X * S.Pj i f))).trace = (Kᴴ * (X - S.L X)).trace := by
  rw [← S.sum_nu_Pj_conj, Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (S.ν_nonneg i), trace_smul, smul_eq_mul]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul, S.Pj_herm]
  have : S.Pj i f * (Kᴴ * S.Pj i f) * (S.Pj i f * X * S.Pj i f) =
      S.Pj i f * (Kᴴ * (S.Pj i f * X * S.Pj i f)) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S.Pj i f) (S.Pj i f), S.Pj_mul_self]
  rw [this, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [S.Pj_mul_self]

lemma lhs_eq_sum_trace {κ : Type*} [Fintype κ] (W : κ → Matrix d d ℂ) :
    lhs W = ∑ a, ((W a)ᴴ * W a).trace.re := by
  simp only [lhs, hs_eq_trace_re]

/-- **The mass identity**: `‖CK‖² = ‖K‖² − D·𝓔(K)`. -/
lemma lhs_CW {κ : Type*} [Fintype κ] (K : κ → Matrix d d ℂ) :
    lhs (S.CW K) = lhs K - Fintype.card d * S.energy K := by
  rw [lhs_eq_sum_trace, lhs_eq_sum_trace, S.energy_eq]
  rcases Nat.eq_zero_or_pos (Fintype.card d) with h0 | h0
  · have : IsEmpty d := Fintype.card_eq_zero_iff.mp h0
    simp [Matrix.trace, Finset.univ_eq_empty]
  rw [mul_div_cancel₀ _ (by exact_mod_cast h0.ne'), ← Finset.sum_sub_distrib,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Complex.re_sum, Fintype.sum_prod_type]
  simp only [CW]
  rw [S.sum_trace_C, Matrix.mul_sub, trace_sub, Complex.sub_re]

lemma lhs_CW_le {κ : Type*} [Fintype κ] (K : κ → Matrix d d ℂ) : lhs (S.CW K) ≤ lhs K := by
  rw [S.lhs_CW]
  have := S.energy_nonneg K
  have : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  nlinarith

/-- `Re ⟨CK, C L K⟩ = D (𝓔(K) − ‖LK‖²)`. -/
lemma re_inner_C_L {κ : Type*} [Fintype κ] (K : κ → Matrix d d ℂ) :
    (∑ p, ((S.CW K p)ᴴ * S.CW (fun a => S.L (K a)) p).trace).re =
      Fintype.card d * (S.energy K - S.lnormL K) := by
  rcases Nat.eq_zero_or_pos (Fintype.card d) with h0 | h0
  · have : IsEmpty d := Fintype.card_eq_zero_iff.mp h0
    simp [Matrix.trace, Finset.univ_eq_empty]
  have hD : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [S.energy_eq, lnormL, lhs_eq_sum_trace, mul_sub, mul_div_cancel₀ _ hD,
    mul_div_cancel₀ _ hD, ← Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.sum_comm,
    Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [CW]
  rw [S.sum_trace_C, Matrix.mul_sub, trace_sub, Complex.sub_re, S.trace_L_adj (K a),
    S.trace_L_adj (K a) (S.L (K a))]


/-! ### `(eq:commute)` -/

/-- The defect list `L(CK) − C(LK)`. -/
noncomputable def Dl {κ : Type*} (K : κ → Matrix d d ℂ) : (ι × Bool) × κ → Matrix d d ℂ :=
  fun p => ((-(√(S.ν p.1.1) / 2) : ℝ) : ℂ) • ∑ j, (S.ν j : ℂ) •
    (S.cm j (S.Pj p.1.1 p.1.2) * K p.2 * S.Pj p.1.1 p.1.2 * S.B j -
      S.Pj p.1.1 p.1.2 * S.B j * K p.2 * S.cm j (S.Pj p.1.1 p.1.2))

lemma L_CW_sub {κ : Type*} (K : κ → Matrix d d ℂ) (p : (ι × Bool) × κ) :
    S.L (S.CW K p) - S.CW (fun a => S.L (K a)) p = S.Dl K p := by
  obtain ⟨⟨i, f⟩, a⟩ := p
  simp only [CW, Dl, map_smul, L_apply, U_apply]
  have hc : ((-(√(S.ν i) / 2) : ℝ) : ℂ) = -(1 / 2 : ℂ) * ((√(S.ν i) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc]
  simp only [cm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, Matrix.mul_assoc]
  rw [show ∀ X Y Z : Matrix d d ℂ, (X - Y) - (X - Z) = Z - Y by
    intro X Y Z
    abel]
  simp only [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  module

/-- **`(eq:commute)`**: `‖L(CK) − C(LK)‖² ≤ D ε / 2` for admissible `K`. -/
lemma lhs_Dl_le {κ : Type*} [Fintype κ] {K : κ → Matrix d d ℂ} (hK : Adm K) {ε : ℝ}
    (hε : ∑ i, ∑ j, S.ν i * S.ν j * (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d) ≤ ε) :
    lhs (S.Dl K) ≤ Fintype.card d * ε / 2 := by
  set Y : ι → Bool → ι → κ → Matrix d d ℂ := fun i f j a =>
    S.cm j (S.Pj i f) * K a * S.Pj i f * S.B j - S.Pj i f * S.B j * K a * S.cm j (S.Pj i f)
  have hY : ∀ i f j, ∑ a, hs (Y i f j a) ≤ 4 * hs (S.cm j (S.Pj i f)) := by
    intro i f j
    have h1 : ∀ a, hs (Y i f j a) ≤ 2 * hs (S.cm j (S.Pj i f) * K a) +
        2 * hs (K a * S.cm j (S.Pj i f)) := by
      intro a
      have := hs_add_le (S.cm j (S.Pj i f) * K a * S.Pj i f * S.B j)
        (-(S.Pj i f * S.B j * K a * S.cm j (S.Pj i f)))
      rw [hs_neg, ← sub_eq_add_neg] at this
      refine this.trans ?_
      have e1 : hs (S.cm j (S.Pj i f) * K a * S.Pj i f * S.B j) ≤ hs (S.cm j (S.Pj i f) * K a) := by
        rw [Matrix.mul_assoc]
        exact hs_mul_right_le (S.PjB_contr_right i j f) _
      have e2 : hs (S.Pj i f * S.B j * K a * S.cm j (S.Pj i f)) ≤
          hs (K a * S.cm j (S.Pj i f)) := by
        have := hs_mul_left_le (S.PjB_contr_left i j f) (K a * S.cm j (S.Pj i f))
        simpa only [Matrix.mul_assoc] using this
      linarith
    have h2 := sum_hs_mul_left_le hK.2 (S.cm j (S.Pj i f))
    have h3 := sum_hs_mul_right_le hK.1 (S.cm j (S.Pj i f))
    calc ∑ a, hs (Y i f j a) ≤ ∑ a, (2 * hs (S.cm j (S.Pj i f) * K a) +
          2 * hs (K a * S.cm j (S.Pj i f))) := sum_le_sum fun a _ => h1 a
      _ ≤ 4 * hs (S.cm j (S.Pj i f)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  have hD : (0 : ℝ) ≤ Fintype.card d := Nat.cast_nonneg _
  have step : lhs (S.Dl K) ≤
      ∑ i, ∑ f, S.ν i / 4 * ∑ j, S.ν j * ∑ a, hs (Y i f j a) := by
    unfold lhs Dl
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => sum_le_sum fun f _ => ?_
    simp only [hs_real_smul]
    have hsq : (-(√(S.ν i) / 2)) ^ 2 = S.ν i / 4 := by
      rw [neg_sq, div_pow, Real.sq_sqrt (S.ν_nonneg i)]; norm_num
    simp only [hsq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by have := S.ν_nonneg i; positivity)
    calc _ ≤ ∑ a, ∑ j, S.ν j * hs (Y i f j a) :=
          sum_le_sum fun a _ => hs_wsum_le S.ν S.ν_nonneg S.ν_sum (fun j => Y i f j a)
      _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_comm
  refine step.trans ?_
  have h4 : ∑ i, ∑ f, S.ν i / 4 * ∑ j, S.ν j * ∑ a, hs (Y i f j a) ≤
      ∑ i, ∑ j, S.ν i * S.ν j * (hs (S.B j * S.B i - S.B i * S.B j) / 2) := by
    refine sum_le_sum fun i _ => ?_
    have hi : 0 ≤ S.ν i / 4 := by have := S.ν_nonneg i; positivity
    calc ∑ f, S.ν i / 4 * ∑ j, S.ν j * ∑ a, hs (Y i f j a)
        ≤ ∑ f, S.ν i / 4 * ∑ j, S.ν j * (4 * hs (S.cm j (S.Pj i f))) :=
          sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hY i f j) (S.ν_nonneg j)) hi
      _ = ∑ j, S.ν i * S.ν j * ∑ f, hs (S.cm j (S.Pj i f)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun f _ => by ring
      _ = _ := by simp only [S.sum_hs_cm_Pj]
  refine h4.trans ?_
  have h5 : ∑ i, ∑ j, S.ν i * S.ν j * (hs (S.B j * S.B i - S.B i * S.B j) / 2) =
      Fintype.card d / 2 *
        ∑ i, ∑ j, S.ν i * S.ν j * (hs (S.B i * S.B j - S.B j * S.B i) / Fintype.card d) := by
    rcases Nat.eq_zero_or_pos (Fintype.card d) with h0 | h0
    · have : IsEmpty d := Fintype.card_eq_zero_iff.mp h0
      simp [hs, Finset.univ_eq_empty]
    have hD' : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← hs_neg (S.B j * S.B i - S.B i * S.B j), neg_sub]
    field_simp
  rw [h5]
  have := mul_le_mul_of_nonneg_left hε (show (0 : ℝ) ≤ Fintype.card d / 2 by positivity)
  linarith

/-- **Energy decay of the check** (ambient form): for admissible `K`,
`𝓔(CK) ≤ (1 − 1/A) 𝓔(K) + ζ/A + √(‖K‖²/D) √(ε/2)`. -/
theorem energy_CW_le [Nonempty d] {A ε ζ : ℝ} (hR : S.Rob A ε ζ) (hA : 0 < A) {κ : Type*}
    [Fintype κ] {K : κ → Matrix d d ℂ} (hK : Adm K) :
    S.energy (S.CW K) ≤ (1 - 1 / A) * S.energy K + ζ / A +
      √(lhs K / Fintype.card d) * √(ε / 2) := by
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hrob := Rob.all S hR K hK
  have e : ∀ p, ((S.CW K p)ᴴ * S.L (S.CW K p)).trace.re =
      ((S.CW K p)ᴴ * S.CW (fun a => S.L (K a)) p).trace.re +
        ((S.CW K p)ᴴ * S.Dl K p).trace.re := by
    intro p; rw [← S.L_CW_sub, Matrix.mul_sub, trace_sub, Complex.sub_re]; ring
  have h1 : S.energy (S.CW K) * Fintype.card d =
      Fintype.card d * (S.energy K - S.lnormL K) +
        (∑ p, ((S.CW K p)ᴴ * S.Dl K p).trace).re := by
    rw [S.energy_eq, div_mul_cancel₀ _ hD.ne', ← S.re_inner_C_L, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_add_distrib]
    exact sum_congr rfl fun p _ => e p
  have h2 := abs_re_inner_le (S.CW K) (S.Dl K)
  have h3 : √(lhs (S.CW K)) * √(lhs (S.Dl K)) ≤ √(lhs K) * √(Fintype.card d * ε / 2) :=
    mul_le_mul (Real.sqrt_le_sqrt (S.lhs_CW_le K))
      (Real.sqrt_le_sqrt (S.lhs_Dl_le hK hR.comm)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h4 : √(lhs K) * √(Fintype.card d * ε / 2) =
      Fintype.card d * (√(lhs K / Fintype.card d) * √(ε / 2)) := by
    rw [Real.sqrt_div' _ hD.le, mul_div_assoc, Real.sqrt_mul hD.le]
    field_simp
    rw [pow_two, Real.mul_self_sqrt hD.le]
    ring
  have h5 : (S.energy K - ζ) / A ≤ S.lnormL K := by
    rw [div_le_iff₀ hA]; linarith
  have h6 : (1 - 1 / A) * S.energy K + ζ / A = S.energy K - (S.energy K - ζ) / A := by
    field_simp; ring
  rw [h6]
  have h7 : S.energy (S.CW K) * Fintype.card d ≤
      Fintype.card d * (S.energy K - S.lnormL K) +
        Fintype.card d * (√(lhs K / Fintype.card d) * √(ε / 2)) := by
    rw [h1]
    have := (le_abs_self _).trans (h2.trans h3)
    linarith
  have h8 : S.energy (S.CW K) ≤ S.energy K - S.lnormL K +
      √(lhs K / Fintype.card d) * √(ε / 2) := by
    rw [← mul_add, mul_comm (Fintype.card d : ℝ)] at h7
    exact le_of_mul_le_mul_right h7 hD
  linarith

end Setup

end Papers.LowTotalDegree.Joint
