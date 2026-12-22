module

public import Papers.LowTotalDegree.JointMainFinite
public import Papers.LowTotalDegree.MeasurableQuadrature
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic

/-!
# Compact measurable laws of binary observables

The Choi moment of a measurable law determines its conjugation operator, commutator energy,
and pair-commutator error. Finite quadrature of this moment preserves the robust hypotheses
exactly.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

universe u v

open Matrix Finset Choi ChoiMap MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {d : Type u} {α : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace α]

local notation "M" => Matrix d d ℂ
local notation "CM" => Matrix (d × d) (d × d) ℂ

/-- The locus of binary observables in the ambient matrix space. -/
def involutionSet : Set M := {B | B.IsHermitian ∧ B * B = 1}

/-- A Hermitian involution has normalized Hilbert–Schmidt mass one. -/
lemma hs_involution (X : M) (hX : X ∈ involutionSet) : hs X = Fintype.card d := by
  obtain ⟨hH, hsq⟩ := hX
  rw [hs_eq_trace_re, hH.eq, hsq, trace_one, Complex.natCast_re]

/-- The bounded Hermitian involution locus is compact. -/
theorem isCompact_involutionSet : IsCompact (involutionSet (d := d)) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · change IsClosed ({B : M | B.IsHermitian} ∩ {B : M | B * B = 1})
    exact isClosed_setOfPred_isHermitian.inter (isClosed_eq (by fun_prop) continuous_const)
  · have hb : Bornology.IsBounded (Metric.closedBall (0 : M) √(Fintype.card d)) :=
      Metric.isBounded_closedBall
    refine hb.subset ?_
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (by positivity)]
    intro i j
    have hentry : Complex.normSq (X i j) ≤ hs X := (single_le_sum
      (fun k _ => Complex.normSq_nonneg (X i k)) (mem_univ j)).trans (single_le_sum
        (fun k _ => sum_nonneg fun l _ => Complex.normSq_nonneg (X k l)) (mem_univ i))
    rw [hs_involution X hX, Complex.normSq_eq_norm_sq] at hentry
    exact (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr hentry

/-- A law of Hermitian involutions on an arbitrary measurable sample space. -/
structure ObservableLaw (d α : Type*) [Fintype d] [DecidableEq d] [MeasurableSpace α] where
  B : α → Matrix d d ℂ
  measurable_B : Measurable B
  mem_involutions : ∀ i, B i ∈ involutionSet

namespace ObservableLaw

variable (L : ObservableLaw d α) (μ : Measure α) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma B_herm (i : α) : (L.B i).IsHermitian := (L.mem_involutions i).1

omit [IsProbabilityMeasure μ] in
lemma B_sq (i : α) : L.B i * L.B i = 1 := (L.mem_involutions i).2

omit [IsProbabilityMeasure μ] in
lemma B_aestronglyMeasurable : AEStronglyMeasurable L.B μ := by
  change AEStronglyMeasurable (fun i j k => L.B i j k) μ
  have h : Measurable (fun i j k => L.B i j k) := L.measurable_B
  exact h.aestronglyMeasurable

/-- Continuous functions of the involution with normed values are integrable. -/
lemma integrable_continuous {E : Type*} [NormedAddCommGroup E]
    {f : M → E} (hf : Continuous f) : Integrable (fun i => f (L.B i)) μ := by
  obtain ⟨K, hK⟩ := (isCompact_involutionSet.image hf).isBounded.exists_norm_le
  exact Integrable.of_bound (hf.comp_aestronglyMeasurable (L.B_aestronglyMeasurable μ)) K
    (ae_of_all _ fun i => hK _ ⟨_, L.mem_involutions i, rfl⟩)

omit [DecidableEq d] [Fintype d] in
lemma continuous_atomChoi : Continuous (atomChoi (n := d)) := by
  unfold atomChoi hvec
  apply Continuous.matrix_vecMulVec
  · exact continuous_pi fun i => continuous_apply_apply i.1 i.2
  · exact continuous_pi fun i => continuous_star.comp (continuous_apply_apply i.1 i.2)

omit [IsProbabilityMeasure μ] in
/-- The averaged Choi atom. -/
noncomputable def moment : CM := ∫ i, atomChoi (L.B i) ∂μ

omit [IsProbabilityMeasure μ] in
/-- The averaged involution conjugation. -/
noncomputable def U (X : M) : M := ∫ i, L.B i * X * L.B i ∂μ

omit [IsProbabilityMeasure μ] in
/-- The generator in the normalized operator statement. -/
noncomputable def generator (X : M) : M := (1 / 2 : ℂ) • (X - L.U μ X)

private noncomputable def ofChoiAt (X : M) : CM →L[ℝ] M :=
  ⟨{ toFun := fun C => ofChoi C X
     map_add' := fun _ _ => by rw [ofChoi_add, LinearMap.add_apply]
     map_smul' := fun _ _ => by
       simp only [rsmul, ofChoi_smul, LinearMap.smul_apply, RingHom.id_apply] },
    continuous_ofChoi X⟩

/-- A law's conjugation operator is determined by its Choi moment. -/
lemma U_eq_ofChoi (X : M) :
    L.U μ X = ofChoi (L.moment μ) X := by
  have hI := L.integrable_continuous μ (E := CM) (continuous_atomChoi (d := d))
  have hh := (ofChoiAt X).integral_comp_comm hI
  have hB (i : α) : (L.B i)ᴴ = L.B i := (L.B_herm i).eq
  change (∫ i, ofChoi (atomChoi (L.B i)) X ∂μ) = ofChoi (L.moment μ) X at hh
  simpa only [atomChoi, ofChoi_vec, hB, U] using hh

/-- A finite setup matching the Choi moment matches the generator exactly. -/
lemma U_match {ι : Type*} [Fintype ι] (S : Setup d ι)
    (h : L.moment μ = ∑ j, (S.ν j : ℂ) • atomChoi (S.B j)) (X : M) :
    L.U μ X = S.U X := by
  rw [L.U_eq_ofChoi μ, h, ofChoi_sum, LinearMap.sum_apply]
  simp only [ofChoi_smul, LinearMap.smul_apply, atomChoi, ofChoi_vec, S.Bstar, Setup.U_apply]

lemma generator_match {ι : Type*} [Fintype ι] (S : Setup d ι)
    (h : L.moment μ = ∑ j, (S.ν j : ℂ) • atomChoi (S.B j)) (X : M) :
    L.generator μ X = S.L X := by rw [generator, L.U_match μ S h, S.L_apply]

/-- Score of one effect under the best choice of its measurable sign. -/
noncomputable def absScore (F B : M) : ℝ := |Setup.tauR (F * B)|

omit [DecidableEq d] in
lemma continuous_absScore (F : M) : Continuous (absScore F) := by
  unfold absScore Setup.tauR
  fun_prop

/-- Exact quadrature preserves the Choi moment and any finite family of effect scores. -/
theorem exists_quadrature_setup {J : Type v} [Finite J] (T : J → M) :
    ∃ (I : Type (max u v)) (_ : Fintype I) (S : Setup d I),
      L.moment μ = ∑ j, (S.ν j : ℂ) • atomChoi (S.B j) ∧
      ∀ a, (∫ i, absScore (T a) (L.B i) ∂μ) =
        ∑ j, S.ν j * absScore (T a) (S.B j) := by
  have := Fintype.ofFinite J
  let f (X : M) : CM × (J → ℝ) := (atomChoi X, fun a => absScore (T a) X)
  have hf : Continuous f :=
    continuous_atomChoi.prodMk (continuous_pi fun a => continuous_absScore (T a))
  have hfm : AEStronglyMeasurable (fun i => f (L.B i)) μ :=
    hf.comp_aestronglyMeasurable (L.B_aestronglyMeasurable μ)
  have hi := L.integrable_continuous μ (E := CM × (J → ℝ)) hf
  obtain ⟨I, _, B, w, hB, hw, hw1, H⟩ :=
    exists_compact_quadrature μ isCompact_involutionSet f hf L.B
      (ae_of_all _ L.mem_involutions) hfm
  let S : Setup d I := ⟨w, hw, hw1, B, fun i => (hB i).1, fun i => (hB i).2⟩
  refine ⟨I, ‹Fintype I›, S, ?_, ?_⟩
  · have he := congrArg Prod.fst H
    change (∫ i, f (L.B i) ∂μ).1 = _ at he
    rw [fst_integral hi] at he
    simpa only [moment, f, Prod.fst_sum, Prod.smul_fst, rsmul, S] using he
  · intro a
    have h' := congrArg (fun q : CM × (J → ℝ) => q.2 a) H
    let P : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
    have he := P.integral_comp_comm
      ((ContinuousLinearMap.snd ℝ CM (J → ℝ)).integrable_comp hi)
    have hs := snd_integral hi
    change (∫ i, (f (L.B i)).2 a ∂μ) = (∫ i, (f (L.B i)).2 ∂μ) a at he
    rw [← hs] at he
    change (∫ i, f (L.B i) ∂μ).2 a = _ at h'
    rw [← he] at h'
    simpa only [f, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S]
      using h'

/-- Squared commutator with normalized trace. -/
noncomputable def commCost (B X : M) : ℝ := hs (B * X - X * B) / Fintype.card d

omit [DecidableEq d] in
lemma commCost_symm (B X : M) : commCost B X = commCost X B := by
  unfold commCost
  rw [← hs_neg (X * B - B * X), neg_sub]

omit [DecidableEq d] in
lemma continuous_commCost (X : M) : Continuous fun B => commCost B X := by
  unfold commCost hs
  fun_prop [Complex.normSq_eq_norm_sq]

omit [DecidableEq d] in
private noncomputable def tracePair (X : M) : M →L[ℝ] ℝ :=
  ⟨{ toFun := fun Y => (Xᴴ * Y).trace.re
     map_add' := fun _ _ => by rw [Matrix.mul_add, trace_add, Complex.add_re]
     map_smul' := fun _ _ => by
       simp only [rsmul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
         RingHom.id_apply] },
    by fun_prop⟩

private lemma hs_comm_involution {B : M} (hB : B ∈ involutionSet) (X : M) :
    hs (B * X - X * B) = 2 * hs X - 2 * tracePair X (B * X * B) := by
  let S : Setup d Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun _ => B,
    fun _ => hB.1, fun _ => hB.2⟩
  rw [S.hs_comm () X, hs_eq_trace_re]
  rfl

private lemma integral_tracePair_U (X : M) :
    ∫ i, tracePair X (L.B i * X * L.B i) ∂μ = tracePair X (L.U μ X) :=
  (tracePair X).integral_comp_comm (L.integrable_continuous μ
    (show Continuous (fun B : M => B * X * B) by fun_prop))

private lemma integral_hs_comm (X : M) :
    ∫ i, hs (L.B i * X - X * L.B i) ∂μ = 2 * hs X - 2 * tracePair X (L.U μ X) := by
  have h (i : α) := hs_comm_involution (L.mem_involutions i) X
  simp_rw [h]
  rw [integral_sub (integrable_const _) ((L.integrable_continuous μ
    (show Continuous (fun B : M => tracePair X (B * X * B)) by fun_prop)).const_mul 2),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, L.integral_tracePair_U]

/-- The law-averaged commutator square of every fixed matrix matches exactly. -/
theorem integral_commCost_match {ι : Type*} [Fintype ι] (S : Setup d ι)
    (h : L.moment μ = ∑ j, (S.ν j : ℂ) • atomChoi (S.B j)) (X : M) :
    (∫ i, commCost (L.B i) X ∂μ) = ∑ j, S.ν j * commCost (S.B j) X := by
  simp_rw [commCost, ← mul_div_assoc]
  rw [integral_div, ← Finset.sum_div, L.integral_hs_comm, L.U_match μ S h]
  have hp : tracePair X (S.U X) = ∑ j, S.ν j * tracePair X (S.B j * X * S.B j) := by
    simp only [Setup.U_apply, ← rsmul, map_sum, map_smul, smul_eq_mul]
  have hj (j : ι) : S.B j ∈ involutionSet := ⟨S.B_herm j, S.B_sq j⟩
  simp_rw [hs_comm_involution (hj _)]
  simp only [hp, mul_sub, Finset.sum_sub_distrib]
  congr 2
  · rw [← Finset.sum_mul, S.ν_sum, one_mul]
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- A matching Choi moment preserves the independent-pair commutator error. -/
theorem integral_pair_commCost_match {ι : Type*} [Fintype ι] (S : Setup d ι)
    (h : L.moment μ = ∑ j, (S.ν j : ℂ) • atomChoi (S.B j)) :
    (∫ i, ∫ j, commCost (L.B i) (L.B j) ∂μ ∂μ) =
      ∑ i, ∑ j, S.ν i * S.ν j * commCost (S.B i) (S.B j) := by
  have he (i : α) : (∫ j, commCost (L.B i) (L.B j) ∂μ) =
      ∑ j, S.ν j * commCost (L.B i) (S.B j) := by
    have he' : (∫ j, commCost (L.B i) (L.B j) ∂μ) =
        ∫ j, commCost (L.B j) (L.B i) ∂μ :=
      integral_congr_ae (ae_of_all _ fun j => commCost_symm _ _)
    rw [he', L.integral_commCost_match μ S h]
    exact sum_congr rfl fun j _ => congrArg (fun v => S.ν j * v) (commCost_symm _ _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (L.integrable_continuous μ
    (continuous_commCost (S.B i))).const_mul _)]
  simp_rw [integral_const_mul, L.integral_commCost_match μ S h, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [commCost_symm (S.B j) (S.B i)]
  ring

omit [IsProbabilityMeasure μ] in
/-- The measurable-law energy, normalized by the original dimension. -/
noncomputable def energy {κ : Type*} [Fintype κ] (W : κ → M) : ℝ :=
  (1 / 4) * ∫ i, lhs (fun a => L.B i * W a - W a * L.B i) / Fintype.card d ∂μ

omit [IsProbabilityMeasure μ] in
/-- The sum of normalized squared generator outputs. -/
noncomputable def lnormL {κ : Type*} [Fintype κ] (W : κ → M) : ℝ :=
  lhs (fun a => L.generator μ (W a)) / Fintype.card d

omit [IsProbabilityMeasure μ] in
/-- The measurable form of the two short-list robustness hypotheses in the source. -/
structure Rob (A ε ζ : ℝ) : Prop where
  comm : (∫ i, ∫ j, commCost (L.B i) (L.B j) ∂μ ∂μ) ≤ ε
  list : ∀ (k : ℕ) (W : Fin k → M), (∀ a, (W a).IsHermitian) →
    Nat.choose (k + 1) 2 ≤ Fintype.card d ^ 2 → (1 - ∑ a, W a * W a).PosSemidef →
    L.energy μ W ≤ A * L.lnormL μ W + ζ

/-- Energy for any finite list also matches under Choi-moment quadrature. -/
theorem energy_match {ι κ : Type*} [Fintype ι] [Fintype κ] (S : Setup d ι)
    (h : L.moment μ = ∑ j, (S.ν j : ℂ) • atomChoi (S.B j)) (W : κ → M) :
    L.energy μ W = S.energy W := by
  have hcost (i : α) :
      lhs (fun a => L.B i * W a - W a * L.B i) / Fintype.card d =
        ∑ a, commCost (L.B i) (W a) := by simp only [lhs, Finset.sum_div, commCost]
  simp_rw [energy, hcost]
  rw [integral_finsetSum _ (fun a _ => L.integrable_continuous μ (continuous_commCost (W a)))]
  simp_rw [L.integral_commCost_match μ S h]
  rw [Finset.sum_comm]
  simp only [Setup.energy, lhs, Finset.sum_div, Finset.mul_sum, commCost]

/-- Exact finite quadrature of the Choi moment preserves the source's robustness assumptions,
with no enlargement of either error parameter. -/
theorem rob_match {ι : Type*} [Fintype ι] (S : Setup d ι)
    (h : L.moment μ = ∑ j, (S.ν j : ℂ) • atomChoi (S.B j)) {A ε ζ : ℝ}
    (hR : L.Rob μ A ε ζ) : S.Rob A ε ζ := by
  constructor
  · have hc := hR.comm
    rw [L.integral_pair_commCost_match μ S h] at hc
    exact hc
  · intro k W hW hk hadm
    have hnorm : L.lnormL μ W = S.lnormL W := by
      simp only [lnormL, Setup.lnormL, L.generator_match μ S h]
    simpa only [L.energy_match μ S h, hnorm] using hR.list k W hW hk hadm

end ObservableLaw

end Papers.LowTotalDegree.Joint
