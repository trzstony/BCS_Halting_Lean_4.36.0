module

public import Papers.LowTotalDegree.BCSHalting.CVYBitLifting
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Multivariate Lagrange interpolation on a product grid, with a sparse
assignment on the designated bit locations and zero everywhere else on the grid. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open scoped BigOperators

variable {F : Type} [Field F] {h m k : ℕ}

def gridPoint (nodes : Fin h → F) (g : Fin m → Fin h) : Fin m → F :=
  nodes ∘ g

omit [Field F] in
theorem gridPoint_injective {nodes : Fin h → F} (hn : Function.Injective nodes) :
    Function.Injective (gridPoint (m := m) nodes) := by
  intro a b hab
  funext j
  exact hn (congrFun hab j)

noncomputable def gridBasis (nodes : Fin h → F) (a : Fin m → Fin h) :
    MvPolynomial (Fin m) F :=
  ∏ j : Fin m, ∏ v ∈ Finset.univ.erase (a j),
    MvPolynomial.C ((nodes (a j) - nodes v)⁻¹) *
      (MvPolynomial.X j - MvPolynomial.C (nodes v))

theorem gridBasis_degree (nodes : Fin h → F) (a : Fin m → Fin h) :
    (gridBasis nodes a).totalDegree ≤ m * (h - 1) := by
  unfold gridBasis
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, (h - 1) := by
      apply Finset.sum_le_sum
      intro j _
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc
        _ ≤ ∑ _v ∈ Finset.univ.erase (a j), 1 := by
          apply Finset.sum_le_sum
          intro v _
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simp only [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
        _ = h - 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ (a j))]
    _ = m * (h - 1) := by simp

theorem eval_gridBasis {nodes : Fin h → F} (hn : Function.Injective nodes)
    (a g : Fin m → Fin h) :
    MvPolynomial.eval (gridPoint nodes g) (gridBasis nodes a) = if a = g then 1 else 0 := by
  classical
  simp only [gridBasis, map_prod, map_mul, map_sub, MvPolynomial.eval_C,
    MvPolynomial.eval_X, gridPoint, Function.comp_apply]
  split_ifs with he
  · subst g
    apply Finset.prod_eq_one
    intro j _
    apply Finset.prod_eq_one
    intro v hv
    have hne : nodes (a j) - nodes v ≠ 0 :=
      sub_ne_zero.mpr fun hh => (Finset.mem_erase.mp hv).1 (hn hh).symm
    exact inv_mul_cancel₀ hne
  · have hd : ∃ j, g j ≠ a j := by
      by_contra! hc
      exact he (funext hc).symm
    obtain ⟨j, hj⟩ := hd
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    exact Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ (g j)⟩) (by simp)

noncomputable def gridInterpolation (nodes : Fin h → F) (labels : Fin k → Fin m → Fin h) :
    (Fin k → F) →ₗ[F] MvPolynomial (Fin m) F :=
  ∑ i : Fin k, (LinearMap.proj i).smulRight (gridBasis nodes (labels i))

theorem gridInterpolation_apply (nodes : Fin h → F) (labels : Fin k → Fin m → Fin h)
    (a : Fin k → F) :
    gridInterpolation nodes labels a = ∑ i, a i • gridBasis nodes (labels i) := by
  simp [gridInterpolation]

theorem gridInterpolation_degree (nodes : Fin h → F) (labels : Fin k → Fin m → Fin h)
    (a : Fin k → F) :
    (gridInterpolation nodes labels a).totalDegree ≤ m * (h - 1) := by
  rw [gridInterpolation_apply]
  exact MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    (MvPolynomial.totalDegree_smul_le _ _).trans (gridBasis_degree _ _)

theorem eval_gridInterpolation {nodes : Fin h → F} (hn : Function.Injective nodes)
    (labels : Fin k → Fin m → Fin h) (a : Fin k → F) (g : Fin m → Fin h) :
    MvPolynomial.eval (gridPoint nodes g) (gridInterpolation nodes labels a) =
      ∑ i, if labels i = g then a i else 0 := by
  classical
  rw [gridInterpolation_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_gridBasis hn]
  split <;> simp

theorem eval_gridInterpolation_at {nodes : Fin h → F} (hn : Function.Injective nodes)
    {labels : Fin k → Fin m → Fin h} (hl : Function.Injective labels) (a : Fin k → F) (i : Fin k) :
    MvPolynomial.eval (gridPoint nodes (labels i)) (gridInterpolation nodes labels a) = a i := by
  classical
  rw [eval_gridInterpolation hn]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right fun hh => hji (hl hh)
  · exact fun hi => (hi (Finset.mem_univ _)).elim

theorem eval_gridInterpolation_unused {nodes : Fin h → F} (hn : Function.Injective nodes)
    (labels : Fin k → Fin m → Fin h) (a : Fin k → F) {g : Fin m → Fin h}
    (hg : ∀ i, labels i ≠ g) :
    MvPolynomial.eval (gridPoint nodes g) (gridInterpolation nodes labels a) = 0 := by
  classical
  rw [eval_gridInterpolation hn]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (hg i)

variable [Algebra (ZMod 2) F]

/-- Extend the input scalars along the binary subfield and interpolate. -/
noncomputable def bitGridInterpolation (nodes : Fin h → F) (labels : Fin k → Fin m → Fin h) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin m) F :=
  ((gridInterpolation nodes labels).restrictScalars (ZMod 2)).comp
    (LinearMap.pi fun i => (Algebra.linearMap (ZMod 2) F).comp (LinearMap.proj i))

theorem bitGridInterpolation_degree (nodes : Fin h → F)
    (labels : Fin k → Fin m → Fin h) (a : Fin k → ZMod 2) :
    (bitGridInterpolation nodes labels a).totalDegree ≤ m * (h - 1) :=
  gridInterpolation_degree nodes labels fun i => algebraMap (ZMod 2) F (a i)

theorem eval_bitGridInterpolation_at {nodes : Fin h → F} (hn : Function.Injective nodes)
    {labels : Fin k → Fin m → Fin h} (hl : Function.Injective labels)
    (a : Fin k → ZMod 2) (i : Fin k) :
    MvPolynomial.eval (gridPoint nodes (labels i)) (bitGridInterpolation nodes labels a) =
      algebraMap (ZMod 2) F (a i) :=
  eval_gridInterpolation_at hn hl (fun i => algebraMap (ZMod 2) F (a i)) i

theorem eval_bitGridInterpolation_unused {nodes : Fin h → F} (hn : Function.Injective nodes)
    (labels : Fin k → Fin m → Fin h) (a : Fin k → ZMod 2) {g : Fin m → Fin h}
    (hg : ∀ i, labels i ≠ g) :
    MvPolynomial.eval (gridPoint nodes g) (bitGridInterpolation nodes labels a) = 0 :=
  eval_gridInterpolation_unused hn labels (fun i => algebraMap (ZMod 2) F (a i)) hg

end Papers.LowTotalDegree.BCSHalting.CVY
