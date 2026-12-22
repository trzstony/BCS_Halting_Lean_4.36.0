module

public import Papers.LowTotalDegree.BCSHalting.GroupAlgebraPositiveFunctional
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

/-! GNS for the algebraic complex group algebra: the positive quadrature
gives a seminorm on finite sums. Left multiplication by a group element
is isometric, so it completes to a unitary representation on a genuine
Hilbert space. The matrix coefficient of the unit vector is the state. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GroupAlgebraGNS

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GroupAlgebraSOSSeparation
open GroupAlgebraPositiveFunctional
open UniformSpace
open scoped ComplexGroupAlgebraStar InnerProductSpace

variable {G : Type} [Group G]

/-- Type copy restricting the seminorm instances to this state. -/
def PreSpace (_ : State G) := Alg G

instance (φ : State G) : AddCommGroup (PreSpace φ) :=
  inferInstanceAs (AddCommGroup (Alg G))

instance (φ : State G) : Module ℂ (PreSpace φ) :=
  inferInstanceAs (Module ℂ (Alg G))

def asAlg {φ : State G} (x : PreSpace φ) : Alg G := x

def ofAlg (φ : State G) (x : Alg G) : PreSpace φ := x

@[instance_reducible]
def core (φ : State G) : PreInnerProductSpace.Core ℂ (PreSpace φ) where
  inner x y := φ.expectation (star (asAlg x) * asAlg y)
  conj_inner_symm x y := by
    change star (φ.expectation (star (asAlg y) * asAlg x)) =
      φ.expectation (star (asAlg x) * asAlg y)
    rw [← φ.respectsStar, star_mul, star_star]
  re_inner_nonneg x := φ.positive (asAlg x)
  add_left x y z := by
    change φ.expectation (star (asAlg x + asAlg y) * asAlg z) = _
    rw [star_add, add_mul, map_add]
  smul_left x y r := by
    change φ.expectation (star (r • asAlg x) * asAlg y) =
      star r * φ.expectation (star (asAlg x) * asAlg y)
    rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]

instance (φ : State G) : SeminormedAddCommGroup (PreSpace φ) :=
  letI : PreInnerProductSpace.Core ℂ (PreSpace φ) := core φ
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance (φ : State G) : InnerProductSpace ℂ (PreSpace φ) :=
  InnerProductSpace.ofCore (core φ)

theorem pre_norm_sq (φ : State G) (x : PreSpace φ) :
    ‖x‖ ^ 2 = (φ.expectation (gram (asAlg x))).re := by
  change (Real.sqrt (φ.expectation (gram (asAlg x))).re) ^ 2 = _
  exact Real.sq_sqrt (φ.positive (asAlg x))

private theorem gram_left_ofGroup (g : G) (x : Alg G) :
    gram (ofGroup g * x) = gram x := by
  rw [gram, star_mul]
  calc
    _ = star x * (star (ofGroup g) * ofGroup g) * x := by simp only [mul_assoc]
    _ = gram x := by rw [star_ofGroup_mul, mul_one, gram]

def preAction (φ : State G) (g : G) : PreSpace φ →ₗᵢ[ℂ] PreSpace φ where
  toFun x := ofAlg φ (ofGroup g * asAlg x)
  map_add' x y := congrArg (ofAlg φ) (mul_add (ofGroup g) (asAlg x) (asAlg y))
  map_smul' c x := congrArg (ofAlg φ) (mul_smul_comm c (ofGroup g) (asAlg x))
  norm_map' x := by
    change Real.sqrt (φ.expectation (gram (ofGroup g * asAlg x))).re =
      Real.sqrt (φ.expectation (gram (asAlg x))).re
    rw [gram_left_ofGroup]

abbrev Hilbert (φ : State G) := Completion (PreSpace φ)

def completedAction (φ : State G) (g : G) : Hilbert φ →ₗᵢ[ℂ] Hilbert φ :=
  (Completion.toComplₗᵢ.comp (preAction φ g)).fromCompletion

theorem completedAction_coe (φ : State G) (g : G) (x : PreSpace φ) :
    completedAction φ g (x : Hilbert φ) = ((preAction φ g x : PreSpace φ) : Hilbert φ) :=
  LinearIsometry.fromCompletion_apply_coe
    ((Completion.toComplₗᵢ : PreSpace φ →ₗᵢ[ℂ] Hilbert φ).comp (preAction φ g)) x

theorem completedAction_mul (φ : State G) (g h : G) (x : Hilbert φ) :
    completedAction φ (g * h) x = completedAction φ g (completedAction φ h x) := by
  refine congrFun (Completion.ext (completedAction φ (g * h)).continuous
    ((completedAction φ g).continuous.comp (completedAction φ h).continuous) ?_) x
  intro y
  change completedAction φ (g * h) (y : Hilbert φ) =
    completedAction φ g (completedAction φ h (y : Hilbert φ))
  rw [completedAction_coe, completedAction_coe, completedAction_coe]
  congr 1
  exact congrArg (ofAlg φ) (show ofGroup (g * h) * asAlg y =
    ofGroup g * (ofGroup h * asAlg y) by rw [map_mul, mul_assoc])

theorem completedAction_one (φ : State G) (x : Hilbert φ) : completedAction φ 1 x = x := by
  refine congrFun (Completion.ext (completedAction φ 1).continuous continuous_id ?_) x
  intro y
  rw [completedAction_coe]
  congr 1
  exact congrArg (ofAlg φ) (show ofGroup (1 : G) * asAlg y = asAlg y by rw [map_one, one_mul])

def actionIso (φ : State G) (g : G) : Hilbert φ ≃ₗᵢ[ℂ] Hilbert φ :=
  LinearIsometryEquiv.ofSurjective (completedAction φ g) fun x => ⟨completedAction φ g⁻¹ x, by
    rw [← completedAction_mul, mul_inv_cancel, completedAction_one]⟩

private theorem actionIso_apply (φ : State G) (g : G) (x : Hilbert φ) :
    actionIso φ g x = completedAction φ g x := rfl

/-- Unitary GNS representation of the whole abstract group, not just its
finite-dimensional representations. -/
def representation (φ : State G) : G →* (Hilbert φ ≃ₗᵢ[ℂ] Hilbert φ) where
  toFun := actionIso φ
  map_one' := LinearIsometryEquiv.ext fun x => by
    rw [actionIso_apply, completedAction_one]
    rfl
  map_mul' g h := LinearIsometryEquiv.ext fun x => by
    change actionIso φ (g * h) x = actionIso φ g (actionIso φ h x)
    rw [actionIso_apply, actionIso_apply, actionIso_apply, completedAction_mul]

def cyclic (φ : State G) : Hilbert φ := (ofAlg φ (1 : Alg G) : Hilbert φ)

theorem cyclic_coefficient (φ : State G) (g : G) :
    ⟪cyclic φ, representation φ g (cyclic φ)⟫_ℂ = φ.expectation (ofGroup g) := by
  change ⟪cyclic φ, completedAction φ g (cyclic φ)⟫_ℂ = _
  unfold cyclic
  rw [completedAction_coe, Completion.inner_coe]
  change φ.expectation (star (1 : Alg G) * (ofGroup g * 1)) = _
  rw [star_one, one_mul, mul_one]

theorem norm_cyclic (φ : State G) : ‖cyclic φ‖ = 1 := by
  unfold cyclic
  rw [Completion.norm_coe]
  change Real.sqrt (φ.expectation (gram (1 : Alg G))).re = 1
  rw [gram, star_one, one_mul, φ.normalized, Complex.one_re, Real.sqrt_one]

theorem defect_displacement (φ : State G) (g : G) :
    (φ.expectation (defect g).val).re = ‖representation φ g (cyclic φ) - cyclic φ‖ ^ 2 := by
  change (φ.expectation (gram (1 - ofGroup g))).re =
    ‖completedAction φ g (cyclic φ) - cyclic φ‖ ^ 2
  unfold cyclic
  rw [norm_sub_rev, completedAction_coe, ← Completion.coe_sub, Completion.norm_coe, pre_norm_sq]
  change _ = (φ.expectation (gram (1 - ofGroup g * 1))).re
  rw [mul_one]

end Papers.LowTotalDegree.BCSHalting.GroupAlgebraGNS
