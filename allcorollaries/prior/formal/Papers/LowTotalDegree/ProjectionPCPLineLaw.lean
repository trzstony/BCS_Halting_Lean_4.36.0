module

public import Papers.LowTotalDegree.BCSHalting.CanonicalVerifierLines
public import Papers.LowTotalDegree.DiagonalSampling
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic

/-! Canonical affine parameters give the ordinary uniform point on the
selected line. Averaging the ordinary line law then gives the uniform
point marginal needed when the first verifier selects a line. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPLineLaw

open Finset Polynomial EndToEnd DiagonalSampling
open BCSHalting CanonicalVerifierLines LocalVerifierSampler
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m q : ℕ}

def parameterEquiv (e : F ≃ Fin q) (l : Line F m) : F ≃ l.val :=
  Equiv.ofBijective
    (fun t => ⟨CanonicalVerifierLines.point e l t,
      by rw [← CanonicalVerifierLines.line_eq e l]; exact EndToEnd.mem_line.mpr ⟨t, rfl⟩⟩)
    ⟨fun _ _ h => CanonicalVerifierLines.point_injective e l (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      rw [← CanonicalVerifierLines.line_eq e l] at hx
      obtain ⟨t, ht⟩ := EndToEnd.mem_line.mp hx
      exact ⟨t, Subtype.ext ht⟩⟩

/-- The canonical line described by its coordinate polynomials. -/
def polynomial (e : F ≃ Fin q) (l : Line F m) (i : Fin m) : F[X] :=
  C (CanonicalVerifierLines.base e l i) +
    C (CanonicalVerifierLines.step e l i) * X

theorem eval_polynomial (e : F ≃ Fin q) (l : Line F m) (t : F) :
    (fun i => (polynomial e l i).eval t) = CanonicalVerifierLines.point e l t := by
  funext i
  simp only [polynomial, eval_add, eval_mul, eval_C, eval_X, CanonicalVerifierLines.point,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem degree_polynomial (e : F ≃ Fin q) (l : Line F m) (i : Fin m) :
    (polynomial e l i).degree ≤ 1 := by
  unfold polynomial
  refine (degree_add_le _ _).trans (max_le (degree_C_le.trans ?_) ?_)
  · decide
  · simpa only [zero_add] using @degree_mul_le_of_le F _ _ _ _ _ degree_C_le degree_X_le

theorem uniform_parameter (e : F ≃ Fin q) (l : Line F m) (f : (Fin m → F) → ℝ) :
    (𝔼 t : F, f (CanonicalVerifierLines.point e l t)) = avg l.val f := by
  have h : (𝔼 t : F, f (CanonicalVerifierLines.point e l t)) = 𝔼 x : l.val, f x.val :=
    Fintype.expect_equiv (parameterEquiv e l) _ _ (fun _ => rfl)
  rw [h, Fintype.expect_eq_sum_div_card, avg, Fintype.card_coe]
  congr 1
  exact sum_attach _ _

theorem uniform_line_point (hm : 0 < m) (f : (Fin m → F) → ℝ) :
    uniformLineAvg (fun _ x => f x) = 𝔼 x : (Fin m → F), f x := by
  rw [← topAvg_eq_uniformLineAvg hm]
  have hne : (univ.erase (0 : Fin m → F)).Nonempty := by
    let j : Fin m := ⟨0, hm⟩
    let v : Fin m → F := fun i => if i = j then 1 else 0
    have hv : v ≠ 0 := by
      intro h
      exact one_ne_zero (by simpa only [v, ite_true, Pi.zero_apply] using congrFun h j)
    exact ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩⟩
  have h (x : Fin m → F) : avg (univ.erase (0 : Fin m → F)) (fun _ => f x) = f x :=
    avg_const hne (f x)
  simp_rw [h]
  simp only [avg, Fintype.expect_eq_sum_div_card, card_univ]

end Papers.LowTotalDegree.ProjectionPCPLineLaw
