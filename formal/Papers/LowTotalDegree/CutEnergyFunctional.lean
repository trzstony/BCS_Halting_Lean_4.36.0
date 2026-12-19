module

public import Papers.LowTotalDegree.TransferContraction
import Mathlib.Tactic

/-! Choi-linearity of the energy on the cut, using the original ambient commutators. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

variable {n d ι : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] [Fintype ι]
variable (S : Setup d ι) (V : Matrix d n ℂ)

local notation "CM" => Matrix (n × n) (n × n) ℂ

/-- The embedding of an operator on the cut in the original ambient space. -/
def cutEmbed (W : Matrix n n ℂ) : Matrix d d ℂ := V * W * Vᴴ

/-- Compression of the original observables, without the sign projection. -/
def Setup.cutObservable (i : ι) : Matrix n n ℂ := Vᴴ * S.B i * V

omit [Fintype n] [DecidableEq n] in
lemma Setup.cutObservable_isHermitian (i : ι) : (S.cutObservable V i).IsHermitian := by
  unfold Setup.cutObservable Matrix.IsHermitian
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, S.Bstar, Matrix.mul_assoc]

/-- Normalized trace of the cut-channel correlations on the compressed observables. -/
noncomputable def Setup.cutCorr (C : CM) : ℝ :=
  (∑ i, S.ν i *
    ((S.cutObservable V i) * ofChoi C (S.cutObservable V i)).trace.re) / Fintype.card n

/-- The energy on Choi matrices; the identity with ambient Kraus energy is proved below. -/
noncomputable def Setup.cutEnergy (C : CM) : ℝ := (mass C - S.cutCorr V C) / 2

omit [DecidableEq d] in
lemma trace_embed_sq (hV : Vᴴ * V = 1) (W : Matrix n n ℂ) :
    ((cutEmbed V W)ᴴ * cutEmbed V W).trace = (W * Wᴴ).trace := by
  classical
  unfold cutEmbed
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, Matrix.trace_mul_comm V]
  simp only [Matrix.mul_assoc, hV, Matrix.mul_one, Matrix.trace_mul_comm Wᴴ]

omit [DecidableEq n] [DecidableEq d] in
lemma trace_embed_corr (B : Matrix d d ℂ) (W : Matrix n n ℂ) :
    ((cutEmbed V W)ᴴ * (B * cutEmbed V W * B)).trace =
      ((Vᴴ * B * V) * W * (Vᴴ * B * V) * Wᴴ).trace := by
  unfold cutEmbed
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm V]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Wᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] [Fintype d] [DecidableEq d] [Fintype ι] in
lemma ofChoi_choi {κ : Type*} [Fintype κ] (W : κ → Matrix n n ℂ) (X : Matrix n n ℂ) :
    ofChoi (choi W) X = ∑ a, W a * X * (W a)ᴴ := by
  rw [choi, ofChoi_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun a _ => ofChoi_vec (W a) X

/-- An exact trace identity before the rescaling of the ambient energy by cut mass. -/
theorem Setup.cutEnergy_kraus_scaled [Nonempty d] [Nonempty n]
    (hV : Vᴴ * V = 1) {κ : Type*} [Fintype κ] (W : κ → Matrix n n ℂ) :
    (Fintype.card n : ℝ) * S.cutEnergy V (choi W) =
      (Fintype.card d : ℝ) * S.energy (fun a => cutEmbed V (W a)) := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold Setup.cutEnergy Setup.cutCorr mass
  rw [← sub_div, div_right_comm, ← mul_div_assoc, mul_div_cancel_left₀ _ hn]
  rw [S.energy_eq, mul_div_cancel₀ _ hd]
  have hmass : (ofChoi (choi W) 1).trace.re = ∑ a, ((W a) * (W a)ᴴ).trace.re := by
    rw [ofChoi_choi, Matrix.trace_sum, Complex.re_sum]
    simp only [Matrix.mul_one]
  have hcorr (i : ι) :
      ((S.cutObservable V i) * ofChoi (choi W) (S.cutObservable V i)).trace.re =
        ∑ a, ((cutEmbed V (W a))ᴴ * (S.B i * cutEmbed V (W a) * S.B i)).trace.re := by
    rw [ofChoi_choi, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [trace_embed_corr V]
    simp only [Setup.cutObservable, Matrix.mul_assoc]
  have hswap :
      (∑ i, S.ν i *
        ∑ a, ((cutEmbed V (W a))ᴴ * (S.B i * cutEmbed V (W a) * S.B i)).trace.re) =
      ∑ a, ∑ i, S.ν i * ((cutEmbed V (W a))ᴴ * (S.B i * cutEmbed V (W a) * S.B i)).trace.re := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  simp only [hmass, hcorr, S.re_inner_L, trace_embed_sq V hV]
  rw [hswap, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

end Papers.LowTotalDegree.Joint
