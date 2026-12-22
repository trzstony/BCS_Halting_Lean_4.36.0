module

public import Papers.LowTotalDegree.CutEnergyFunctional
import Mathlib.Tactic

/-!
# Choi and ambient Kraus lists on the cut

A finite Choi decomposition is admissible exactly when both its marginals are subunital.
The cut isometry embeds its Kraus operators without changing their unnormalized mass,
and the Choi check corresponds exactly to ambient checking followed by compression.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

variable {n d ι κ I : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
  [Fintype ι] [Fintype κ] [Fintype I]

local notation "CM" => Matrix (n × n) (n × n) ℂ

omit [DecidableEq n] [Fintype n] in
/-- Taking the adjoint CP map takes adjoints of all Kraus operators. -/
lemma conjSwap_choi_list (W : κ → Matrix n n ℂ) :
    conjSwap (choi W) = choi (fun a => (W a)ᴴ) := by
  ext i j
  simp only [conjSwap_apply, choi, Matrix.sum_apply, star_sum, vecMulVec_apply, vecM,
    Pi.star_apply, star_mul', star_star, conjTranspose_apply, Prod.fst_swap, Prod.snd_swap]

/-- Both Choi marginals recover the two conditions for an admissible Kraus list. -/
theorem adm_choi_list_iff (W : κ → Matrix n n ℂ) :
    Setup.Adm W ↔ ChoiMap.Adm (choi W) ∧ ChoiMap.Adm (conjSwap (choi W)) := by
  simp only [Setup.Adm, ChoiMap.Adm, conjSwap_choi_list, ofChoi_choi, Matrix.mul_one,
    conjTranspose_conjTranspose]
  exact and_comm

/-- A positive Choi matrix with bounded marginals has a finite admissible Kraus list. -/
theorem exists_adm_kraus_list {C : CM} (hC : C.PosSemidef) (hL : ChoiMap.Adm C)
    (hR : ChoiMap.Adm (conjSwap C)) :
    ∃ W : n × n → Matrix n n ℂ, C = choi W ∧ Setup.Adm W := by
  obtain ⟨b, hb⟩ := exists_kraus hC
  let W := fun a => unvec (b a)
  have he : C = choi W := hb
  exact ⟨W, he, (adm_choi_list_iff W).mpr ⟨he ▸ hL, he ▸ hR⟩⟩

variable (V : Matrix d n ℂ)

omit [DecidableEq n] [DecidableEq d] [Fintype d] in
lemma cutEmbed_adjoint (W : Matrix n n ℂ) :
    (cutEmbed V W)ᴴ = cutEmbed V Wᴴ := by
  simp only [cutEmbed, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq d] in
lemma cutEmbed_mul (hV : Vᴴ * V = 1) (X Y : Matrix n n ℂ) :
    cutEmbed V X * cutEmbed V Y = cutEmbed V (X * Y) := by
  simp only [cutEmbed, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

omit [DecidableEq n] [DecidableEq d] [Fintype d] in
lemma cutEmbed_sum (W : κ → Matrix n n ℂ) :
    cutEmbed V (∑ a, W a) = ∑ a, cutEmbed V (W a) := by
  simp only [cutEmbed, Matrix.mul_sum, Matrix.sum_mul]

omit [DecidableEq d] in
lemma cutEmbed_support (hV : Vᴴ * V = 1) (W : Matrix n n ℂ) :
    (V * Vᴴ) * cutEmbed V W * (V * Vᴴ) = cutEmbed V W := by
  have hI : cutEmbed V 1 = V * Vᴴ := by simp only [cutEmbed, Matrix.mul_one]
  rw [← hI, cutEmbed_mul V hV, cutEmbed_mul V hV, Matrix.one_mul, Matrix.mul_one]

lemma cutEmbed_compl (hV : Vᴴ * V = 1) : (1 - V * Vᴴ).PosSemidef := by
  apply contr_adj
  rw [hV, sub_self]
  exact PosSemidef.zero

/-- Isometric embedding preserves both Kraus admissibility inequalities. -/
theorem cutEmbed_adm (hV : Vᴴ * V = 1) {W : κ → Matrix n n ℂ} (hW : Setup.Adm W) :
    Setup.Adm (fun a => cutEmbed V (W a)) := by
  have hB {X : Matrix n n ℂ} (hX : (1 - X).PosSemidef) : (1 - cutEmbed V X).PosSemidef := by
    have h := (cutEmbed_compl V hV).add (hX.mul_mul_conjTranspose_same V)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at h
    rw [show (1 - V * Vᴴ) + (V * Vᴴ - V * X * Vᴴ) = 1 - cutEmbed V X by
      simp only [cutEmbed]; abel] at h
    exact h
  unfold Setup.Adm
  simp only [cutEmbed_adjoint, cutEmbed_mul V hV, ← cutEmbed_sum V]
  exact ⟨hB hW.1, hB hW.2⟩

omit [DecidableEq d] in
/-- Unnormalized mass is unchanged by embedding on the cut. -/
lemma lhs_cutEmbed (hV : Vᴴ * V = 1) (W : κ → Matrix n n ℂ) :
    lhs (fun a => cutEmbed V (W a)) = lhs W := by
  simp only [lhs, hs_eq_trace_re, trace_embed_sq V hV, Matrix.trace_mul_comm (W _)]

omit [DecidableEq d] in
/-- Ambient Kraus mass in terms of normalized Choi mass on the cut. -/
lemma lhs_cutEmbed_eq_mass [Nonempty n] (hV : Vᴴ * V = 1) (W : κ → Matrix n n ℂ) :
    lhs (fun a => cutEmbed V (W a)) = Fintype.card n * mass (choi W) := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mass, ofChoi_choi, Matrix.trace_sum, Complex.re_sum, mul_div_cancel₀ _ hn]
  simp only [lhs, hs_eq_trace_re, trace_embed_sq V hV, Matrix.mul_one]

lemma mass_le_one_of_adm {C : CM} (hC : ChoiMap.Adm C) : mass C ≤ 1 := by
  have hP : (1 - ofChoi C 1).PosSemidef := hC
  have h := (Complex.nonneg_iff.mp hP.trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re] at h
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hz | hp
  · simp only [mass, hz, Nat.cast_zero, div_zero, zero_le_one]
  · rw [mass, div_le_iff₀ (by exact_mod_cast hp), one_mul]
    linarith

omit [DecidableEq d] in
/-- The cut dimension is no larger than the ambient dimension. -/
lemma cutEmbed_card_le (hV : Vᴴ * V = 1) : Fintype.card n ≤ Fintype.card d := by
  classical
  have h := (Complex.nonneg_iff.mp (cutEmbed_compl V hV).trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_mul_comm V, hV, Matrix.trace_one, Matrix.trace_one,
    Complex.sub_re, Complex.natCast_re, Complex.natCast_re] at h
  exact_mod_cast (sub_nonneg.mp h)

omit [DecidableEq n] in
/-- The weighted compressed list that realizes one agreement check. -/
noncomputable def checkedKraus (w : I → ℝ) (Z : I → Matrix n n ℂ)
    (W : κ → Matrix n n ℂ) (a : I × κ) : Matrix n n ℂ :=
  (√(w a.1) : ℂ) • (Z a.1 * W a.2 * Z a.1)

omit [DecidableEq n] in
/-- One check of a Choi matrix is the Choi matrix of the checked Kraus family. -/
theorem agreementCheck_choi_list {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (Z : I → Matrix n n ℂ) (W : κ → Matrix n n ℂ) :
    agreementCheck w Z (choi W) = choi (checkedKraus w Z W) := by
  change (∑ i, (w i : ℂ) • (sandwichMatrix (Z i) * choi W * (sandwichMatrix (Z i))ᴴ)) = _
  rw [choi, choi, Fintype.sum_prod_type]
  simp only [Matrix.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  have he : vecM (checkedKraus w Z W (i, a)) =
      (√(w i) : ℂ) • hvec (Z i * W a * Z i) := rfl
  change (w i : ℂ) • (sandwichMatrix (Z i) * vecMulVec (hvec (W a)) (star (hvec (W a))) *
    (sandwichMatrix (Z i))ᴴ) = _
  rw [sandwich_atom, he, star_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hw i)]

namespace Setup

variable (S : Setup d ι)

local notation "ZCut" => S.cutProjection V
local notation "wCut" => (fun j : ι × Bool => S.ν (Prod.fst j))
local notation "PCut" => (V * Vᴴ)

omit [DecidableEq n] [Fintype κ] in
/-- Embedding the checked Kraus list gives ambient checking and compression by the cut. -/
lemma cutEmbed_checkedKraus (W : κ → Matrix n n ℂ) (a : (ι × Bool) × κ) :
    cutEmbed V (checkedKraus wCut ZCut W a) =
      PCut * S.CW (fun b => cutEmbed V (W b)) a * PCut := by
  simp only [cutEmbed, checkedKraus, cutProjection, CW, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- The weighted check on the cut preserves admissibility of the Kraus list. -/
theorem checkedKraus_adm (hV : Vᴴ * V = 1) {W : κ → Matrix n n ℂ} (hW : Adm W) :
    Adm (checkedKraus wCut ZCut W) := by
  exact adm_sandwich wCut (fun j => S.ν_nonneg j.1) ZCut
    (fun j => (S.cutProjection_psd V j).isHermitian.eq)
    (S.cutProjection_isContractive V hV) (S.sum_cutProjection_sq_le V hV) hW

/-- One check of a positive Choi matrix preserves both bounded marginals. -/
theorem agreementCheck_cut_adm (hV : Vᴴ * V = 1)
    {C : CM} (hC : C.PosSemidef) (hL : ChoiMap.Adm C) (hR : ChoiMap.Adm (conjSwap C)) :
    ChoiMap.Adm (agreementCheck wCut ZCut C) ∧
      ChoiMap.Adm (conjSwap (agreementCheck wCut ZCut C)) := by
  obtain ⟨W, rfl, hW⟩ := exists_adm_kraus_list hC hL hR
  rw [agreementCheck_choi_list (w := wCut) (fun j => S.ν_nonneg j.1) ZCut W]
  exact (adm_choi_list_iff _).mp (S.checkedKraus_adm V hV hW)

end Setup

end Papers.LowTotalDegree.Joint
