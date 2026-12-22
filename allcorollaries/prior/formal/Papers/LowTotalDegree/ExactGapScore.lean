module

public import Papers.LowTotalDegree.ExactGapMass
public import Papers.LowTotalDegree.MeasurableScore
public import TauCeti.Analysis.InnerProductSpace.NormalOperator
import Mathlib.Tactic

/-! A common orthonormal eigenbasis gives the sharp joint-sign score. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap MeasureTheory
open scoped ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

local notation "M" => Matrix d d ℂ

omit [DecidableEq d] [Fintype ι] in
/-- A commuting family of Hermitian matrices has a common orthonormal eigenbasis. -/
theorem gap_common_eigenbasis (C : ι → M) (hC : ∀ i, (C i).IsHermitian)
    (hcomm : ∀ i j, Commute (C i) (C j)) :
    ∃ (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (z : ι → d → ℂ),
      ∀ i j, C i *ᵥ ⇑(b j) = z i j • ⇑(b j) := by
  classical
  let T (i : ι) := (C i).toEuclideanLin
  have hT (i : ι) : IsStarNormal (T i) :=
    ((LinearMap.isSymmetric_iff_isSelfAdjoint (T i)).mp
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hC i))).isStarNormal
  have ht : Pairwise (fun i j => Commute (T i) (T j)) := fun i j _ =>
    (hcomm i j).map (Matrix.toLpLinAlgEquiv 2)
  obtain ⟨b, z, hb⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    T hT ht (κ := d) finrank_euclideanSpace.symm
  exact ⟨b, z, fun i j => by
    simpa only [T, Matrix.toLpLin_apply, WithLp.ofLp_smul] using congr(⇑$(hb i j))⟩

private noncomputable def gapBasisEffect (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (j : d) : M := vecMulVec (⇑(b j)) (star (⇑(b j)))

private lemma gap_basis_sum (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) :
    ∑ j, gapBasisEffect b j = 1 := by
  classical
  let e := EuclideanSpace.basisFun d ℂ
  have he := e.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  suffices h : ∑ j, gapBasisEffect b j = e.toBasis.toMatrix b * (e.toBasis.toMatrix b)ᴴ by
    exact h.trans he
  ext i j
  simp only [gapBasisEffect, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    conjTranspose_apply, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, e, EuclideanSpace.basisFun_repr]

omit [DecidableEq d] in
private lemma gap_trace_in_basis (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (X : M) :
    X.trace = ∑ j, ip (⇑(b j)) (X *ᵥ ⇑(b j)) := by
  classical
  have h := trace_mul_gram X (fun j => ⇑(b j))
  change (X * ∑ j, gapBasisEffect b j).trace = _ at h
  simpa only [gap_basis_sum b, Matrix.mul_one, ip] using h

omit [DecidableEq d] in
private lemma gap_basis_nsq (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (j : d) :
    nsq (⇑(b j)) = 1 := by
  rw [nsq_eq_norm]
  change ‖b j‖ ^ 2 = 1
  rw [b.orthonormal.norm_eq_one, one_pow]

private lemma gap_trace_atom_le (X Y : M) (hX : X.IsHermitian)
    (hXb : (1 - X).PosSemidef ∧ (1 + X).PosSemidef)
    (v : d → ℂ) (hv : nsq v = 1) {z : ℂ} (he : X *ᵥ v = z • v) :
    (ip v ((Xᴴ * Y) *ᵥ v)).re ≤ |(ip v (Y *ᵥ v)).re| := by
  have hunit : ip v v = 1 := by rw [← nsq_eq, hv, Complex.ofReal_one]
  have hzq : ip v (X *ᵥ v) = z := by
    rw [he, ip, dotProduct_smul, ← ip, hunit, smul_eq_mul, mul_one]
  have hZi : z.im = 0 := by
    have h := hX.im_star_dotProduct_mulVec_self v
    change (ip v (X *ᵥ v)).im = 0 at h
    rwa [hzq] at h
  have hU := re_qf_nonneg hXb.1 v
  have hL := re_qf_nonneg hXb.2 v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at hU
  rw [add_mulVec, one_mulVec, dotProduct_add, Complex.add_re] at hL
  change 0 ≤ (ip v v).re - (ip v (X *ᵥ v)).re at hU
  change 0 ≤ (ip v v).re + (ip v (X *ᵥ v)).re at hL
  rw [hunit, hzq, Complex.one_re] at hU hL
  have habs : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq : ip v ((Xᴴ * Y) *ᵥ v) = ip (X *ᵥ v) (Y *ᵥ v) := by
    simp only [ip, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  rw [hq, he, ip, star_smul, smul_dotProduct, ← ip, smul_eq_mul, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, hZi, neg_zero, zero_mul, sub_zero]
  calc
    _ ≤ |z.re * (ip v (Y *ᵥ v)).re| := le_abs_self _
    _ = |z.re| * |(ip v (Y *ᵥ v)).re| := abs_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right habs (abs_nonneg _)).trans_eq (one_mul _)

private lemma gap_basis_score_ge [Nonempty d] (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (X Y : M) (hX : X.IsHermitian)
    (hXb : (1 - X).PosSemidef ∧ (1 + X).PosSemidef)
    (z : d → ℂ) (he : ∀ j, X *ᵥ ⇑(b j) = z j • ⇑(b j))
    (hpair : hs X = (Xᴴ * Y).trace.re) :
    hs X / Fintype.card d ≤ ObservableLaw.sampleScore (gapBasisEffect b) Y := by
  have hD : 0 ≤ (Fintype.card d : ℝ) := Nat.cast_nonneg _
  rw [hpair, gap_trace_in_basis b, Complex.re_sum, Finset.sum_div]
  unfold ObservableLaw.sampleScore
  refine sum_le_sum fun j _ => ?_
  rw [ObservableLaw.absScore, Setup.tauR, abs_div, abs_of_nonneg hD]
  refine div_le_div_of_nonneg_right ((gap_trace_atom_le X Y hX hXb _ (gap_basis_nsq b j)
    (he j)).trans_eq ?_) hD
  unfold ip gapBasisEffect
  rw [dotProduct_eq_trace]

private lemma gap_sum_padding {K J A : Type*} [Fintype K] [Fintype J] [AddCommMonoid A]
    (e : K ↪ J) (f : J → A) (hf : ∀ j ∉ Set.range e, f j = 0) :
    ∑ j, f j = ∑ j, f (e j) := by
  classical
  calc
    _ = ∑ j ∈ univ.map e, f j := by
      symm
      refine sum_subset (subset_univ _) fun j _ h => hf j ?_
      rintro ⟨i, rfl⟩
      exact h (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
    _ = _ := sum_map _ e _

/-- The fixed-point basis yields a capped POVM achieving the sharp finite-law bound. -/
theorem Setup.exactGap_finite_score [Nonempty d] (S : Setup d ι) {A ε : ℝ}
    (hA : 1 ≤ A) (hR : S.Rob A ε 0) :
    ∃ F : ScoreLabel d → M, EffectPOVM F ∧
      1 - A * ε / 4 ≤ ObservableLaw.finiteScore S F := by
  classical
  obtain ⟨b, z, he⟩ := gap_common_eigenbasis S.gapCentral S.gapCentral_herm S.gapCentral_commute
  let P := gapBasisEffect b
  have hP : EffectPOVM P := ⟨fun _ => posSemidef_vecMulVec_self_star _, gap_basis_sum b⟩
  have hd : 1 ≤ Fintype.card d := Fintype.card_pos
  have hcard : Fintype.card d ≤ Fintype.card (ScoreLabel d) := by
    rw [Fintype.card_fin]
    exact (le_self_pow₀ hd (by norm_num : (2 : ℕ) ≠ 0)).trans (Nat.le_succ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let F : ScoreLabel d → M := Function.extend e P (fun _ => 0)
  have hFi (j : d) : F (e j) = P j := e.injective.extend_apply _ _ _
  have hFo (s : ScoreLabel d) (h : s ∉ Set.range e) : F s = 0 :=
    Function.extend_apply' _ _ _ h
  have hF : EffectPOVM F := by
    refine ⟨fun s => ?_, ?_⟩
    · by_cases h : s ∈ Set.range e
      · obtain ⟨j, rfl⟩ := h
        rw [hFi]
        exact hP.1 j
      · rw [hFo _ h]
        exact PosSemidef.zero
    · rw [gap_sum_padding e F hFo]
      simp only [hFi, hP.2]
  have hscore (B : M) : ObservableLaw.sampleScore F B = ObservableLaw.sampleScore P B := by
    unfold ObservableLaw.sampleScore
    rw [gap_sum_padding e _ (fun j hj => by
      simp [hFo j hj, ObservableLaw.absScore, Setup.tauR])]
    exact sum_congr rfl fun j _ => by rw [hFi]
  refine ⟨F, hF, (S.gapCentral_mass hA hR).trans ?_⟩
  unfold ObservableLaw.finiteScore
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (S.ν_nonneg i)
  rw [hscore]
  exact gap_basis_score_ge b (S.gapCentral i) (S.B i) (S.gapCentral_herm i)
    (S.gapCentral_bounds i) (z i) (he i) (S.gapCentral_trace i)

end Papers.LowTotalDegree.Joint
