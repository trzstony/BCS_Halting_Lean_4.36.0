module

public import Papers.LowTotalDegree.BCSHalting.FreshDilation
public import Papers.LowTotalDegree.BCSHalting.EnsembleDefect
public import Papers.LowTotalDegree.RevisedTensor.DilationGram
import Mathlib.Tactic

/-! Selecting the fresh point's matching outcome leaves a feasible PSD ensemble. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N H I J Q A L : Type*} [Fintype N] [Fintype H] [Fintype I] [Fintype J]
  [Fintype Q] [Fintype A] [Fintype L] [DecidableEq N]

omit [Fintype H] [Fintype Q] [Fintype L] in
open scoped Classical in
theorem fresh_gram_feasible (U : I → Matrix N J ℂ)
    (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    (K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    (hK₁ : ∑ a, K a * K a = 1)
    (label : I → A) (X : Matrix N N ℂ) :
    (X * Xᴴ - ∑ i, (X * K (label i) * U i) * (X * K (label i) * U i)ᴴ).PosSemidef := by
  have hpart (a : A) : (1 - ∑ i ∈ univ.filter (fun i => label i = a),
      U i * (U i)ᴴ).PosSemidef := by
    have hn := Matrix.posSemidef_sum (univ.filter (fun i => ¬label i = a))
      (fun i _ => Matrix.posSemidef_self_mul_conjTranspose (U i))
    have hh := hU.add hn
    rw [← sum_filter_add_sum_filter_not univ (fun i => label i = a)] at hh
    convert hh using 1
    abel
  have hh := Matrix.posSemidef_sum univ fun a (_ : a ∈ (univ : Finset A)) =>
    (hpart a).mul_mul_conjTranspose_same (X * K a)
  have hleft (a : A) : (X * K a) * 1 * (X * K a)ᴴ = X * (K a * K a) * Xᴴ := by
    simp only [Matrix.mul_one, Matrix.conjTranspose_mul, (hK a).eq, Matrix.mul_assoc]
  have hright (a : A) :
      (X * K a) * (∑ i ∈ univ.filter (fun i => label i = a), U i * (U i)ᴴ) * (X * K a)ᴴ =
        ∑ i ∈ univ.filter (fun i => label i = a), (X * K (label i) * U i) *
          (X * K (label i) * U i)ᴴ := by
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change (∑ a, (X * K a) * (1 - ∑ i ∈ univ.filter (fun i => label i = a),
    U i * (U i)ᴴ) * (X * K a)ᴴ).PosSemidef at hh
  simp only [Matrix.mul_sub, Matrix.sub_mul, hleft, hright, sum_sub_distrib] at hh
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hK₁, Matrix.mul_one] at hh
  rw [sum_fiberwise_eq_sum_filter (s := univ) (t := univ) (g := label)] at hh
  simpa using hh

omit [Fintype N] [Fintype H] [Fintype A] [DecidableEq N] in
open scoped Classical in
theorem fresh_return_ensemble (p : Q → ℝ) (hp : ∀ q, 0 ≤ p q) (hp₁ : ∑ q, p q = 1)
    (C : Q → I → Matrix N J ℂ) (label : I → L) (ρ : Matrix N N ℂ)
    (hC : ∀ q, (ρ - ∑ i, C q i * (C q i)ᴴ).PosSemidef) :
    ∃ W : Option L → Matrix N N ℂ, Ensemble ρ W ∧
      ∀ l, W (some l) = ∑ q, (p q : ℂ) •
        ∑ i ∈ univ.filter (fun i => label i = l), C q i * (C q i)ᴴ := by
  let A (l : L) := ∑ q, (p q : ℂ) •
    ∑ i ∈ univ.filter (fun i => label i = l), C q i * (C q i)ᴴ
  let R := ρ - ∑ l, A l
  let W : Option L → Matrix N N ℂ := fun l => l.elim R A
  have ht : (∑ l, A l) = ∑ q, (p q : ℂ) • ∑ i, C q i * (C q i)ᴴ := by
    dsimp only [A]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← smul_sum, sum_fiberwise_eq_sum_filter (s := univ) (t := univ) (g := label)]
    simp
  have hh := Matrix.posSemidef_sum (R := ℂ) univ fun q _ => (hC q).smul (hp q)
  have hR : R.PosSemidef := by
    change (∑ q, (p q : ℂ) • (ρ - ∑ i, C q i * (C q i)ᴴ)).PosSemidef at hh
    change (ρ - ∑ l, A l).PosSemidef
    rw [ht]
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, ← Complex.ofReal_sum, hp₁,
      Complex.ofReal_one, one_smul] at hh
    exact hh
  refine ⟨W, ⟨?_, ?_⟩, fun l => rfl⟩
  · intro l
    cases l with
    | none => exact hR
    | some l =>
      exact Matrix.posSemidef_sum _ fun q _ =>
        (Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_self_mul_conjTranspose
          (C q i)).smul (Complex.nonneg_iff.mpr ⟨hp q, rfl⟩)
  · rw [Fintype.sum_option]
    change (ρ - ∑ l, A l) + ∑ l, A l = ρ
    exact sub_add_cancel _ _

omit [Fintype H] [Fintype A] [Fintype L] [Fintype Q] in
open scoped Classical in
theorem fresh_supported_columns (W : I → Matrix N J ℂ)
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (hW : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef) :
    ∃ U : I → Matrix N J ℂ, (∀ i, X * U i = W i) ∧
      (1 - ∑ i, U i * (U i)ᴴ).PosSemidef := by
  let σ : Option I → Matrix N N ℂ := fun i =>
    i.elim (X * X - ∑ j, W j * (W j)ᴴ) (fun j => W j * (W j)ᴴ)
  have hσ (i : Option I) : (σ i).PosSemidef := by
    cases i with
    | none => exact hW
    | some j => exact Matrix.posSemidef_self_mul_conjTranspose (W j)
  have hs : ∑ i, σ i = X * X := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  let P := cfc PGM.fP (X * X)
  let D := cfc PGM.fR (X * X)
  have hD : D.IsHermitian := PGM.cfc_herm _ _
  have hP : P.IsHermitian := PGM.cfc_herm _ _
  have hXP : X * D = P := by
    have hX₂ : (X * X).PosSemidef := by
      simpa only [hX.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose X
    have h := sqrt_mul_support_inverse hX₂
    rwa [CFC.sqrt_mul_self _ hX.nonneg] at h
  have hPW (i) : P * W i = W i := by
    have h := PGM.supp_sigma hσ (some i)
    rw [hs] at h
    change P * (W i * (W i)ᴴ) = W i * (W i)ᴴ at h
    have hk : ((P - 1) * W i) * ((P - 1) * W i)ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul]
      simp only [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]
      have he : P * W i * (W i)ᴴ = W i * (W i)ᴴ := by simpa only [Matrix.mul_assoc] using h
      rw [he]
      abel
    have he := Matrix.self_mul_conjTranspose_eq_zero.mp hk
    simpa only [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] using he
  refine ⟨fun i => D * W i, fun i => by rw [← Matrix.mul_assoc, hXP, hPW], ?_⟩
  have htotal := PGM.R_omega_R hσ
  rw [hs] at htotal
  change D * (X * X) * D = P at htotal
  have hc := hW.mul_mul_conjTranspose_same D
  rw [hD.eq, Matrix.mul_sub, Matrix.sub_mul, htotal] at hc
  have hp := PGM.one_sub_supp_psd hσ
  rw [hs] at hp
  have hh := hp.add hc
  simp only [Matrix.mul_sum, Matrix.sum_mul] at hh
  have he : (1 - P + (P - ∑ i, D * (W i * (W i)ᴴ) * D)) =
      1 - ∑ i, D * (W i * (W i)ᴴ) * D := by abel
  rw [he] at hh
  simpa only [Matrix.conjTranspose_mul, hD.eq, Matrix.mul_assoc] using hh

omit [Fintype H] in
open scoped Classical in
theorem fresh_point_update (p : Q → ℝ) (hp : ∀ q, 0 ≤ p q) (hp₁ : ∑ q, p q = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ q, Comparison.IsPOVM (M q))
    (W : I → Matrix N J ℂ) {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (hW : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (label : I → L) (atPoint : L → Q → A) :
    ∃ (U : I → Matrix N J ℂ) (W' : Option L → Matrix N N ℂ),
      (∀ i, X * U i = W i) ∧ (1 - ∑ i, U i * (U i)ᴴ).PosSemidef ∧
      Ensemble (X * X) W' ∧ ∀ l,
      W' (some l) = ∑ q, (p q : ℂ) • ∑ i ∈ univ.filter (fun i => label i = l),
        (X * CFC.sqrt (M q (atPoint (label i) q)) * U i) *
          (X * CFC.sqrt (M q (atPoint (label i) q)) * U i)ᴴ := by
  obtain ⟨U, hU, hcap⟩ := fresh_supported_columns W hX hW
  let C (q : Q) (i : I) := X * CFC.sqrt (M q (atPoint (label i) q)) * U i
  have hC (q : Q) : (X * X - ∑ i, C q i * (C q i)ᴴ).PosSemidef := by
    have he (a : A) : CFC.sqrt (M q a) * CFC.sqrt (M q a) = M q a :=
      CFC.sqrt_mul_sqrt_self _ ((hM q).1 a).nonneg
    have hs : (∑ a, CFC.sqrt (M q a) * CFC.sqrt (M q a)) = 1 := by
      simp only [he, (hM q).2]
    have h := fresh_gram_feasible U hcap (fun a => CFC.sqrt (M q a))
      (fun a => (CFC.sqrt_nonneg (M q a)).posSemidef.isHermitian) hs
      (fun i => atPoint (label i) q) X
    rwa [hX.isHermitian.eq] at h
  obtain ⟨V, hV, hform⟩ := fresh_return_ensemble p hp hp₁ C label (X * X) hC
  exact ⟨U, V, hU, hcap, hV, hform⟩

end Papers.LowTotalDegree.BCSHalting
