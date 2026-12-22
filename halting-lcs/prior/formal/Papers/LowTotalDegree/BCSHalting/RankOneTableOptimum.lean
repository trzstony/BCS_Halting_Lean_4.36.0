module

public import Papers.LowTotalDegree.BCSHalting.SharpEnsembleBound
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

universe uN uQ uA

variable {N : Type uN} {Q : Type uQ} {A : Type uA} [Fintype N] [Fintype Q] [Fintype A] [Nonempty A]

omit [Nonempty A] in
open scoped Classical in
noncomputable def rankOneTableCost (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) (u : N → ℂ) :
    ℝ := sInf (Set.range fun f : Q → A => realForm (abstainingCosts p M (some f)) u u)
omit [Fintype A] in
open scoped Classical in
theorem rank_one_table_best [Finite A] (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) (u : N → ℂ) :
    ∃ f : Q → A, realForm (abstainingCosts p M (some f)) u u = rankOneTableCost p M u ∧
      ∀ g : Q → A, rankOneTableCost p M u ≤ realForm (abstainingCosts p M (some g)) u u := by
  classical
  let F (f : Q → A) := realForm (abstainingCosts p M (some f)) u u
  have hfinite : (Set.range F).Finite := Set.finite_range F
  have hn : (Set.range F).Nonempty := Set.range_nonempty _
  obtain ⟨r, hr⟩ := hfinite.isCompact.exists_isLeast hn
  obtain ⟨f, hf⟩ := hr.1
  have he : rankOneTableCost p M u = r := hr.csInf_eq
  exact ⟨f, hf.trans he.symm, fun g => he.trans_le (hr.2 ⟨g, rfl⟩)⟩

set_option maxHeartbeats 500000 in
-- Regroup the given weighted rank-one decomposition by a best table per column.
open scoped Classical in
theorem table_optimum_le_rank_one {I : Type*} [Fintype I]
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (ρ : Matrix N N ℂ) (hρ : ρ.PosSemidef)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : I → N → ℂ)
    (hsum : (∑ i, (w i : ℂ) • columnOuter (u i) (u i)) = ρ) :
    tableEnsembleOptimum p M ρ ≤ ∑ i, w i * rankOneTableCost p M (u i) := by
  classical
  choose f hf hmin using fun i => rank_one_table_best p M (u i)
  let C (g : Q → A) := abstainingCosts p M (some g)
  let T (i : I) := (w i : ℂ) • columnOuter (u i) (u i)
  let G (g : Q → A) := ∑ i ∈ univ.filter (fun i => f i = g), T i
  have hT (i : I) : (T i).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star (u i)).smul (Complex.nonneg_iff.mpr ⟨hw i, rfl⟩)
  have hG : Ensemble ρ G := by
    refine ⟨fun g => Matrix.posSemidef_sum _ fun i _ => hT i, ?_⟩
    unfold G
    rw [sum_fiberwise_eq_sum_filter (s := univ) (t := univ) (g := f)]
    simpa [T] using hsum
  have hcost : ensembleCost C G = ∑ i, w i * rankOneTableCost p M (u i) := by
    simp only [ensembleCost, G, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (f i)]
    · simp only [ite_true]
      dsimp only [T]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, trace_column_outer]
      exact congrArg (w i * ·) (hf i)
    · intro g _ hg; simp [Ne.symm hg]
    · simp
  let g₀ : Q → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  obtain ⟨V, hV, hmin⟩ := ensemble_minimizer ρ hρ C g₀
  have ht : tableEnsembleOptimum p M ρ = ensembleCost C V := by
    unfold tableEnsembleOptimum
    refine IsLeast.csInf_eq ⟨⟨V, hV, rfl⟩, ?_⟩
    rintro r ⟨T, hT, rfl⟩
    exact hmin T hT
  exact ht.le.trans ((hmin G hG).trans hcost.le)

set_option maxHeartbeats 500000 in
-- Normalize the nonzero columns of an attained minimum and compare the two objectives.
open scoped Classical in
theorem rank_one_table_attainment
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (ρ : Matrix N N ℂ) (hρ : ρ.PosSemidef) :
    ∃ (I : Type (max uN uQ uA)) (_ : Fintype I) (w : I → ℝ) (u : I → N → ℂ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, vectorSquare (u i) = 1) ∧
      (∑ i, (w i : ℂ) • columnOuter (u i) (u i)) = ρ ∧
      (∑ i, w i * rankOneTableCost p M (u i)) = tableEnsembleOptimum p M ρ := by
  classical
  let g₀ : Q → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  let C (f : Q → A) := abstainingCosts p M (some f)
  obtain ⟨V, hV, hmin⟩ := ensemble_minimizer ρ hρ C g₀
  have ht : tableEnsembleOptimum p M ρ = ensembleCost C V := by
    unfold tableEnsembleOptimum
    refine IsLeast.csInf_eq ⟨⟨V, hV, rfl⟩, ?_⟩
    rintro r ⟨T, hT, rfl⟩
    exact hmin T hT
  let W (f : Option (Q → A)) := f.elim 0 V
  have hW : Ensemble ρ W := by
    refine ⟨?_, ?_⟩
    · intro f; cases f
      · exact Matrix.PosSemidef.zero
      · exact hV.1 _
    · rw [Fintype.sum_option]
      simpa only [W, Option.elim_none, Option.elim_some, zero_add] using hV.2
  let Z (f : Q → A) := CFC.sqrt (V f)
  have hZ (f : Q → A) : (Z f).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hZW (f : Q → A) : Z f * Z f = W (some f) := CFC.sqrt_mul_sqrt_self _ (hV.1 _).nonneg
  obtain ⟨u, hu, _, _, hGram, hcost⟩ := normalized_table_columns ρ W hW Z hZ hZW C
  let w (i : NonzeroTableColumn Z) := vectorSquare (matrixColumn (Z i.1.1) i.1.2)
  have hw (i) : 0 ≤ w i := (vectorSquare_pos i.2).le
  have hg : (∑ i, (w i : ℂ) • columnOuter (u i) (u i)) = ρ := by
    simpa only [w, W, Option.elim_none, sub_zero] using hGram
  refine ⟨NonzeroTableColumn Z, inferInstance, w, u, hw, hu, hg, le_antisymm ?_ ?_⟩
  · calc
      _ ≤ ∑ i, w i * realForm (C i.1.1) (u i) (u i) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
        obtain ⟨_, _, h⟩ := rank_one_table_best p M (u i)
        exact h i.1.1
      _ = ensembleCost C V := hcost
      _ = _ := ht.symm
  · exact table_optimum_le_rank_one p M ρ hρ w hw u hg

variable {S G : Type*} [Fintype S] [Fintype G]

open scoped Classical in
theorem sharp_rank_one_prediction
    (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (hcoll : ∀ b z g k, val b z g ≠ val b z k →
      (∑ x, if val b x g = val b x k then law.joint b z x else 0) ≤
        (∑ x, law.joint b z x) / 2)
    (B : S → G → Matrix N N ℂ) (hB : ∀ b, Comparison.IsPOVM (B b))
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ b, (law.marginal b x : ℂ) •
        ∑ g ∈ univ.filter (fun g => val b x g = a), B b g) =
      (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosSemidef) :
    ∃ (I : Type (max uN uQ uA)) (_ : Fintype I) (w : I → ℝ) (u : I → N → ℂ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, vectorSquare (u i) = 1) ∧
      (∑ i, (w i : ℂ) • columnOuter (u i) (u i)) = X * X ∧
      (∑ i, w i * rankOneTableCost law.point M (u i)) ≤
        (2 : ℝ) ^ 121 * blockDefect law.point M X := by
  have hρ : (X * X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose X
  obtain ⟨I, inst, w, u, hw, hu, hg, hc⟩ := rank_one_table_attainment law.point M (X * X) hρ
  refine ⟨I, inst, w, u, hw, hu, hg, ?_⟩
  rw [hc]
  exact (sharp_ensemble_optima law val hcoll B hB M hM havg hX).1

end Papers.LowTotalDegree.BCSHalting
