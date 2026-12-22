module

public import Papers.LowTotalDegree.BCSHalting.LocalVerifierSampler
public import Papers.LowTotalDegree.BCSHalting.RecoveryAffineWords
public import Papers.LowTotalDegree.BCSHalting.RecoveryMaskMarginals
import Mathlib.Tactic

/-! Turn the decoded intercept/slope pair on a punctured line into a legal
degree-one word, with the exact parametrization of the public sampler. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryLineExtension

open Matrix Finset MvPolynomial LocalVerifierSampler
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

theorem direction_nonzero_coord (l : Line F n) : ∃ i, direction l i ≠ 0 := by
  by_contra! h
  exact direction_ne_zero l (funext h)

noncomputable def axis (l : Line F n) : Fin n := (direction_nonzero_coord l).choose

theorem axis_nonzero (l : Line F n) : direction l (axis l) ≠ 0 :=
  (direction_nonzero_coord l).choose_spec

/-- Extend along one axis whose coefficient is nonzero in the fixed line
direction. No decoder measurement depends on the sampled point. -/
noncomputable def extendPolynomial (l : Line F n) (u v : F) : MvPolynomial (Fin n) F :=
  C u + C (v / direction l (axis l)) * (X (axis l) + C (-base l (axis l)))

noncomputable def extendLine (l : Line F n) (u v : F) : (Fin n → F) → F :=
  fun x => eval x (extendPolynomial l u v)

theorem extendPolynomial_degree (l : Line F n) (u v : F) :
    (extendPolynomial l u v).totalDegree ≤ 1 := by
  unfold extendPolynomial
  apply (totalDegree_add _ _).trans
  rw [totalDegree_C]
  refine max_le (by decide) ((totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add]
  exact (totalDegree_add _ _).trans (by rw [totalDegree_X, totalDegree_C]; decide)

theorem extendLine_code (l : Line F n) (u v : F) :
    extendLine l u v ∈ EndToEnd.code F n 1 := by
  classical
  exact mem_filter.mpr ⟨mem_univ _, ⟨extendPolynomial l u v, extendPolynomial_degree l u v,
    fun _ => rfl⟩⟩

theorem extendLine_parameter (l : Line F n) (u v z : F) :
    extendLine l u v (point l z) = u + z * v := by
  simp only [extendLine, extendPolynomial, map_add, map_mul, eval_C, eval_X, point, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have h : base l (axis l) + z * direction l (axis l) + -base l (axis l) =
      z * direction l (axis l) := by ring
  rw [h]
  field_simp [axis_nonzero l]

/-- Parameterization of the finite line as a genuine equivalence. -/
noncomputable def parameterEquiv (l : Line F n) : F ≃ l.val :=
  Equiv.ofBijective (fun z => ⟨point l z, point_mem l z⟩) <|
    ⟨fun _ _ h => point_injective l (congrArg Subtype.val h), by
      rintro ⟨p, hp⟩
      rw [← line_eq l] at hp
      obtain ⟨z, hz⟩ := EndToEnd.mem_line.mp hp
      exact ⟨z, Subtype.ext hz⟩⟩

theorem uniform_parameter (l : Line F n) (f : (Fin n → F) → ℝ) :
    (𝔼 z : F, f (point l z)) = 𝔼 p : l.val, f p.val := by
  exact Fintype.expect_equiv (parameterEquiv l) _ _ (fun _ => rfl)

end Papers.LowTotalDegree.BCSHalting.RecoveryLineExtension
