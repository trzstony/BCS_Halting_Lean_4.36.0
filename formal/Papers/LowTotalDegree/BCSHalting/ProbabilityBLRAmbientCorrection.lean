module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAmbientProjections
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRNormalMass
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractSeparation
import Mathlib.Tactic

/-! The manuscript's abstract BLR result on the projections of an ambient
commutative finite von Neumann algebra with faithful normal tracial state. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAmbientCorrection

open Filter Set
open ProbabilityBLRAmbientProjections ProbabilityBLRNormalMass
open ProbabilityBLRAbstractOrbitLaw ProbabilityBLRAbstractCorrection
open ProbabilityBLRManuscript ProbabilityBLRAbstractPullback
open TracialPOneSignRounding EJPrecisionBounds
open scoped ENNReal Topology symmDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) [Fact (ProbabilityBLRAmbientProjections.IsCommutative M)]

local instance : Algebra ℂ M := inferInstanceAs (Algebra ℂ M.toStarSubalgebra)

local instance (priority := 10000) : BooleanAlgebra (Proj M) := projectionBoolean M

local instance (priority := 10000) : PartialOrder (Proj M) :=
  (projectionBoolean M).toPartialOrder

local instance (priority := 10000) : Preorder (Proj M) :=
  (projectionBoolean M).toPartialOrder.toPreorder

local instance (priority := 10000) : LE (Proj M) :=
  (projectionBoolean M).toPartialOrder.toPreorder.toLE

/-- Only the projection-chain consequence of normality is needed. The
multiplication is commutative, so traciality of the functional is automatic. -/
structure FaithfulNormalTrace where
  trace : M →ₗ[ℂ] ℂ
  normalized : trace 1 = 1
  positive : ∀ x : M, 0 ≤ (trace (star x * x)).re
  faithful : ∀ x : M, (trace (star x * x)).re = 0 → x = 0
  normal : ∀ (f : ℕ → Proj M) (p : Proj M), Monotone f → IsLUB (Set.range f) p →
    Tendsto (fun i => (trace (f i).val).re) atTop (𝓝 (trace p.val).re)

variable (τ : FaithfulNormalTrace M)

theorem projection_star (p : Proj M) : star p.val = p.val :=
  Subtype.ext (operator_starProjection M p).isSelfAdjoint.star_eq

def projectionMassR (p : Proj M) : ℝ := (τ.trace p.val).re

theorem projectionMassR_nonneg (p : Proj M) : 0 ≤ projectionMassR M τ p := by
  have hp : p.val * p.val = p.val := p.property
  simpa only [projectionMassR, projection_star M p, hp] using τ.positive p.val

theorem projectionMassR_eq_zero (p : Proj M) (hp : projectionMassR M τ p = 0) : p = ⊥ := by
  apply Subtype.ext
  apply τ.faithful
  have he : p.val * p.val = p.val := p.property
  simpa only [projectionMassR, projection_star M p, he] using hp

def projectionNormalMass : NormalMass (Proj M) where
  value p := ENNReal.ofReal (projectionMassR M τ p)
  bot := by
    change ENNReal.ofReal (τ.trace 0).re = 0
    simp
  top := by
    change ENNReal.ofReal (τ.trace 1).re = 1
    simp [τ.normalized]
  add := by
    intro p q hd
    have hh : p.val * q.val = 0 := congrArg Subtype.val (disjoint_iff.mp hd)
    have hs : projectionMassR M τ (p ⊔ q) =
        projectionMassR M τ p + projectionMassR M τ q := by
      change (τ.trace (p.val + q.val - p.val * q.val)).re = _
      rw [hh, sub_zero, map_add, Complex.add_re]
      rfl
    exact (congrArg ENNReal.ofReal hs).trans
      (ENNReal.ofReal_add (projectionMassR_nonneg M τ p) (projectionMassR_nonneg M τ q))
  faithful := by
    intro p hp
    apply projectionMassR_eq_zero M τ
    have h := congrArg ENNReal.toReal hp
    simpa only [ENNReal.toReal_ofReal (projectionMassR_nonneg M τ p), ENNReal.toReal_zero]
      using h
  normal := by
    intro f p hm hl
    have h (q : Proj M) :
        (ENNReal.ofReal (projectionMassR M τ q)).toReal = projectionMassR M τ q :=
      ENNReal.toReal_ofReal (projectionMassR_nonneg M τ q)
    change Tendsto (fun n => (ENNReal.ofReal (projectionMassR M τ (f n))).toReal) atTop
      (𝓝 (ENNReal.ofReal (projectionMassR M τ p)).toReal)
    rw [show (fun n => (ENNReal.ofReal (projectionMassR M τ (f n))).toReal) =
      (fun n => projectionMassR M τ (f n)) from funext fun n => h (f n), h p]
    exact τ.normal f p hm hl

abbrev projectionMetric := hammingMetric (projectionNormalMass M τ)

theorem projection_hamming_complete : @CompleteSpace (Proj M)
    (projectionMetric M τ).toUniformSpace :=
  complete_hamming (projectionNormalMass M τ) (projectionJoin M) (projectionJoin_isLUB M)

variable {G : Type*} [Group G]

/-- The action of an algebra automorphism on projections via the inherited
commutative operator ring. Star-preserving automorphisms are a special case. -/
def projectionPerm (e : M ≃+* M) : Equiv.Perm (Proj M) where
  toFun p := ⟨e p.val, by
    change e p.val * e p.val = e p.val
    rw [← map_mul, p.property]⟩
  invFun p := ⟨e.symm p.val, by
    change e.symm p.val * e.symm p.val = e.symm p.val
    rw [← map_mul, p.property]⟩
  left_inv p := Subtype.ext (e.symm_apply_apply p.val)
  right_inv p := Subtype.ext (e.apply_symm_apply p.val)

def projectionAction (α : G →* (M ≃+* M)) : G →* Equiv.Perm (Proj M) where
  toFun g := projectionPerm M (α g)
  map_one' := by rw [map_one]; ext p; rfl
  map_mul' g h := by rw [map_mul]; ext p; rfl

@[simp] theorem projectionAction_val (α : G →* (M ≃+* M)) (g : G) (p : Proj M) :
    (projectionAction M α g p).val = α g p.val := rfl

theorem projectionAction_mono (α : G →* (M ≃+* M)) (g : G) :
    Monotone (projectionAction M α g) := by
  intro p q hp
  change (projectionAction M α g p).val * (projectionAction M α g q).val =
    (projectionAction M α g p).val
  rw [projectionAction_val, projectionAction_val, ← map_mul]
  exact congrArg (α g) hp

theorem projectionAction_mass (α : G →* (M ≃+* M))
    (hτ : ∀ g x, τ.trace (α g x) = τ.trace x) (g : G) (p : Proj M) :
    (projectionNormalMass M τ).value (projectionAction M α g p) =
      (projectionNormalMass M τ).value p := by
  change ENNReal.ofReal (τ.trace (α g p.val)).re = ENNReal.ofReal (τ.trace p.val).re
  rw [hτ]

theorem scalar_trace (c : ℂ) : τ.trace (algebraMap ℂ M c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, τ.trace.map_smul, τ.normalized, smul_eq_mul, mul_one]

include τ in
theorem projection_ergodic (α : G →* (M ≃+* M))
    (hErg : ∀ x : M, (∀ g : G, α g x = x) → ∃ c : ℂ, x = algebraMap ℂ M c)
    (p : Proj M) (hp : ∀ g : G, projectionAction M α g p = p) :
    p = ⊥ ∨ p = ⊤ := by
  obtain ⟨c, hc⟩ := hErg p.val (fun g => congrArg Subtype.val (hp g))
  have hh := p.property
  change p.val * p.val = p.val at hh
  rw [hc, ← map_mul] at hh
  have hcc : c * c = c := by
    simpa only [scalar_trace M τ] using congrArg τ.trace hh
  have hprod : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hcc, sub_self]
  rcases mul_eq_zero.mp hprod with h | h
  · apply Or.inl
    apply Subtype.ext
    change p.val = 0
    simpa [h] using hc
  · apply Or.inr
    apply Subtype.ext
    change p.val = 1
    simpa [sub_eq_zero.mp h] using hc

theorem correction_and_separation (n : ℕ) (T : Transports n)
    (α : CoordGroup n →* (M ≃+* M))
    (hτ : ∀ g x, τ.trace (α g x) = τ.trace x)
    (hErg : ∀ x : M, (∀ g : CoordGroup n, α g x = x) → ∃ c : ℂ, x = algebraMap ℂ M c)
    (hr : 10 ^ (12 : ℕ) ≤ n + 4) :
    let v := projectionAction M α
    let S := abstractSigns n v (projection_ergodic M τ α hErg)
    let d := @dist (Proj M) (projectionMetric M τ).toDist
    let eta := @etaIn n (Proj M) (projectionMetric M τ) S
    let rho := @rhoIn n (Proj M) (projectionMetric M τ) S T
    (∀ p q, codewordIn n S T p → codewordIn n S T q → p ≠ q →
      1 / 2 - 1 / 10000 ≤ d p q ∧ d p q ≤ 1 / 2 + 1 / 10000) ∧
    (∀ p, ∃ q, codewordIn n S T q ∧ d p q ≤
      (100 + 1204 * (pOneFactor n : ℝ) ^ 2) * (eta p + rho p)) ∧
    (∀ p, eta p = 0 → rho p ≤ 1 / 100 →
      ∃ q, codewordIn n S T q ∧ d p q ≤ 3 * rho p) :=
  @ProbabilityBLRAbstractSeparation.correction_and_separation (Proj M) (projectionMetric M τ)
    n T (projectionBoolean M) (projection_hamming_complete M τ)
    (projectionNormalMass M τ).toMass (projectionAction M α) (projectionAction_mono M α)
    (fun _ _ => rfl) (projectionAction_mass M τ α hτ) (projection_ergodic M τ α hErg) hr

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAmbientCorrection
