module
public import Papers.LowTotalDegree.BCSHalting.AlgebraicGermMatrices
public import Papers.LowTotalDegree.BCSHalting.AlgebraicGermUnits
public import Papers.LowTotalDegree.BCSHalting.FiniteMatrixSpecialization
import Mathlib.Tactic

/-! Elementary matrices over a ring of coordinate germs have the
canonical germ of elementary matrices. This map acts on actual
finite matrices, not a formal presentation of root symbols. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryMatrixGerms
open Filter Matrix FiniteMatrixSpecialization
open AlgebraicGermMatrices AlgebraicGermUnits
variable {ι n R : Type} [Fintype n] [DecidableEq n] [Ring R] (ω : Filter ι)

def unitGerm : (Matrix n n (Germ ω R))ˣ →* Germ ω (Matrix n n R)ˣ :=
  (AlgebraicGermUnits.equiv ω).symm.toMonoidHom.comp
    (Units.map (AlgebraicGermMatrices.equiv ω).symm.toMonoidHom)

theorem units_entries (f : ι → (Matrix n n R)ˣ) :
    unitGerm ω (Units.map (AlgebraicGermMatrices.equiv ω).toMonoidHom
      (unitsToGerm ω (f : Germ ω (Matrix n n R)ˣ))) = (f : Germ ω (Matrix n n R)ˣ) := by
  let e : Germ ω (Matrix n n R) ≃+* Matrix n n (Germ ω R) := AlgebraicGermMatrices.equiv ω
  let a : Germ ω (Matrix n n R)ˣ ≃* (Germ ω (Matrix n n R))ˣ := AlgebraicGermUnits.equiv ω
  change a.symm (Units.map e.symm.toMonoidHom (Units.map e.toMonoidHom (a f))) = f
  apply a.injective
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  change e.symm (e (a f).val) = (a f).val
  exact e.symm_apply_apply _

set_option maxHeartbeats 800000 in
-- Matrix entries and unit coercions of the two algebraic germ equivalences are elaborated together.
theorem unitGerm_transvection {i j : n} (hij : i ≠ j) (a : ι → R) :
    unitGerm ω (transvectionUnit i j hij (a : Germ ω R)) =
      ((fun k => transvectionUnit i j hij (a k)) : Germ ω (Matrix n n R)ˣ) := by
  let f (k : ι) : (Matrix n n R)ˣ := transvectionUnit i j hij (a k)
  have he : Units.map (AlgebraicGermMatrices.equiv ω).toMonoidHom
      (unitsToGerm ω (f : Germ ω (Matrix n n R)ˣ)) =
      transvectionUnit i j hij (a : Germ ω R) := by
    apply Units.ext
    ext x y
    change ((fun k : ι => (1 + Matrix.single i j (a k)) x y) : Germ ω R) =
      (1 + Matrix.single i j (a : Germ ω R)) x y
    symm
    rw [Matrix.add_apply]
    have h1 : ((1 : Matrix n n (Germ ω R)) x y) =
        ((fun _ : ι => (1 : Matrix n n R) x y) : Germ ω R) := by
      by_cases h : x = y <;> simp [Matrix.one_apply, h] <;> rfl
    have hs : (Matrix.single i j (a : Germ ω R)) x y =
        ((fun k : ι => Matrix.single i j (a k) x y) : Germ ω R) := by
      by_cases hi : i = x
      · subst x
        by_cases hj : j = y
        · subst y; simp [Matrix.single]
        · simp [Matrix.single, hj]; rfl
      · simp [Matrix.single, hi]; rfl
    rw [h1, hs, ← Germ.coe_add]
    rfl
  rw [← he, units_entries]


end Papers.LowTotalDegree.BCSHalting.ElementaryMatrixGerms
