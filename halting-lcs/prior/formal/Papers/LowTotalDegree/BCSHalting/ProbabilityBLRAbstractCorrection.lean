module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractOrbitCovariance
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractPullback
import Mathlib.Tactic

/-! The manuscript's countable-orbit route without spatiality of the original
probability algebra, presented with its complete Hamming metric. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractCorrection

open MeasureTheory Filter Set
open ProbabilityBLRAbstractCylinder ProbabilityBLRAbstractCylinderBoolean
open ProbabilityBLRAbstractOrbitLaw ProbabilityBLRAbstractOrbitCovariance
open ProbabilityBLRAbstractPullback ProbabilityBLRManuscript
open ProbabilityBLRSignCompleteness ProbabilityBLRInvariantIteration ProbabilityBLRCodeSeparation
open TracialPOneSignRounding EJPOneProjection EJPrecisionBounds
open scoped ENNReal symmDiff

variable {B : Type} [BooleanAlgebra B] [MetricSpace B] [CompleteSpace B]
variable (m : Mass B)
variable (n : ℕ) (v : CoordGroup n →* Equiv.Perm B)
variable (hOrder : ∀ g, Monotone (v g))
variable (hDist : ∀ a b : B, dist a b = (m.value (a ∆ b)).toReal)
variable (hMass : ∀ g a, m.value (v g a) = m.value a)
variable (hErg : ∀ a : B, (∀ g, v g a = a) → a = ⊥ ∨ a = ⊤)
variable (A : B)

omit [MetricSpace B] [CompleteSpace B] in
private theorem mapped_xor (e : B ≃o B) (a b : B) :
    e (a ∆ b) = e a ∆ e b := by
  calc
    e (a ∆ b) = e (a \ b) ⊔ e (b \ a) := map_sup e _ _
    _ = e a ∆ e b := congrArg₂ (· ⊔ ·) (map_sdiff' e a b) (map_sdiff' e b a)

private def actIso (g : CoordGroup n) : B ≃o B :=
  (v g).toOrderIso (hOrder g) (by
    change Monotone (((v g)⁻¹ : Equiv.Perm B) : B → B)
    rw [← map_inv]
    exact hOrder g⁻¹)

include hOrder hDist hMass in
omit [CompleteSpace B] in
private theorem action_isometry (g : CoordGroup n) : Isometry (v g) := by
  apply Isometry.of_dist_eq
  intro x y
  have he := mapped_xor (actIso n v hOrder g) x y
  change v g (x ∆ y) = v g x ∆ v g y at he
  rw [hDist, hDist, ← he, hMass]

include hDist in
omit [CompleteSpace B] in
private theorem xor_continuous_abs : Continuous (fun p : B × B => p.1 ∆ p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / 2, by positivity, fun q hq => ?_⟩
  have hRight (x y z : B) : dist (x ∆ z) (y ∆ z) = dist x y := by
    rw [hDist, hDist, symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]
  have hLeft (x y z : B) : dist (z ∆ x) (z ∆ y) = dist x y := by
    rw [symmDiff_comm z x, symmDiff_comm z y, hRight]
  have hh := dist_triangle (q.1 ∆ q.2) (p.1 ∆ q.2) (p.1 ∆ p.2)
  rw [hRight, hLeft] at hh
  have hp := max_lt_iff.mp hq
  exact hh.trans_lt (by linarith only [hp.1, hp.2])

include hErg in
/-- The original abstract action, keeping the Boolean symmetric difference. -/
def abstractSigns : AbstractSigns n B where
  zero := ⊥
  one := ⊤
  xor := symmDiff
  act := v
  ergodic := hErg

/-- The original orbit indexed by the actual elementary group. -/
def orbitFamily (g : CoordGroup n) : B := v g A

local notation "law₀" => law m (orbitFamily n v A)

include hOrder hMass in
omit [MetricSpace B] [CompleteSpace B] in
theorem orbit_shift_preserves (g : CoordGroup n) :
    MeasurePreserving (shift g) law₀ law₀ := by
  refine shift_preserves (orbitFamily n v A) m g (actIso n v hOrder g⁻¹) (fun i => ?_) (hMass g⁻¹)
  change v (g⁻¹ * i) A = v g⁻¹ (v i A)
  rw [map_mul]
  rfl

def cylImage (C : finiteEvents law₀) : B :=
  valueOf (orbitFamily n v A) C.property

include hDist in
omit [CompleteSpace B] in
theorem cyl_isometry : Isometry (cylImage m n v A) := by
  apply Isometry.of_dist_eq
  intro C D
  change dist (valueOf (orbitFamily n v A) C.property)
    (valueOf (orbitFamily n v A) D.property) =
      (law m (orbitFamily n v A)).real (C.val.neg ∆ D.val.neg)
  refine (hDist _ _).trans ?_
  have hx := valueOf_xor (orbitFamily n v A) C.property D.property
  have he := law_valueOf (orbitFamily n v A) m (symmDiff_mem_cylinder C.property D.property)
  exact (congrArg (fun x => (m.value x).toReal) hx.symm).trans
    (congrArg ENNReal.toReal he.symm)

include hDist in
/-- Cylinder evaluation extended from the measured spatial orbit law. -/
def orbitPullback :
    Pullback n (abstractSigns n v hErg) law₀ shift
      (orbit_shift_preserves m n v hOrder hMass A) where
  image := extend law₀ (cylImage m n v A)
  isometry := extend_isometry _ _ (cyl_isometry m n v hDist A)
  map_zero := (extend_cylinder _ _ (cyl_isometry m n v hDist A)
    ⟨emptyEvent law₀, empty_mem_measurableCylinders _⟩).trans (valueOf_bot _)
  map_one := (extend_cylinder _ _ (cyl_isometry m n v hDist A)
    ⟨topEvent law₀, univ_mem_measurableCylinders _⟩).trans (valueOf_top _)
  map_xor C D := by
    exact extend_binary _ _ (cyl_isometry m n v hDist A) (xor_continuous _)
      (xor_continuous_abs m hDist)
      (fun S T => symmDiff_mem_cylinder S.property T.property)
      (fun S T => valueOf_xor _ S.property T.property) C D
  equivariant g C := by
    have hshift := orbit_shift_preserves m n v hOrder hMass A
    have hcov (i : CoordGroup n) : orbitFamily n v A ((g⁻¹)⁻¹ * i) =
        v g (orbitFamily n v A i) := by
      simp only [inv_inv, orbitFamily, map_mul]
      rfl
    exact extend_equivariant _ _ (cyl_isometry m n v hDist A)
      (move_isometry _ shift hshift g).continuous
      (action_isometry m n v hOrder hDist hMass g).continuous
      (fun S => preimage_shift_cylinder g⁻¹ S.property)
      (fun S => valueOf_shift (orbitFamily n v A) g⁻¹
        (actIso n v hOrder g) hcov S.property) C

def rootSet : Set (CoordGroup n → Bool) := {x | x 1 = true}

theorem root_cylinder :
    rootSet n ∈ measurableCylinders (fun _ : CoordGroup n => Bool) := by
  let I : Finset (CoordGroup n) := {1}
  let i : I := ⟨1, Finset.mem_singleton_self 1⟩
  let S : Set (I → Bool) := {x | x i = true}
  have hs : MeasurableSet S := by
    change MeasurableSet ((fun x : I → Bool => x i) ⁻¹' {true})
    exact measurable_pi_apply i (MeasurableSet.singleton true)
  have he : rootSet n = cylinder I S := rfl
  rw [he]
  exact cylinder_mem_measurableCylinders _ _ hs

def rootEvent : Events law₀ :=
  ⟨rootSet n, MeasurableSet.of_mem_measurableCylinders (root_cylinder n)⟩

omit [MetricSpace B] [CompleteSpace B] in
theorem root_value : valueOf (orbitFamily n v A) (root_cylinder n) = A := by
  classical
  apply repr_injective
  rw [repr_valueOf]
  ext x
  change bits (orbitFamily n v A) x 1 = true ↔ x ∈ repr A
  rw [bits, decide_eq_true_eq]
  change x ∈ repr (v 1 A) ↔ _
  rw [map_one]
  rfl

theorem pullback_root :
    (orbitPullback m n v (hOrder := hOrder) (hDist := hDist) (hMass := hMass)
      (hErg := hErg) (A := A)).image (rootEvent m n v A) = A := by
  exact (extend_cylinder _ _ (cyl_isometry m n v hDist A)
    ⟨rootEvent m n v A, root_cylinder n⟩).trans (root_value n v A)

include hOrder hDist hMass in
/-- Abstract §7 correction by the actual orbit law and its Hamming-continuous
pullback, with the original sign and prescribed transports kept throughout. -/
theorem correction (T : Transports n) (hr : 10 ^ (12 : ℕ) ≤ n + 4) :
    let M := abstractSigns n v hErg
    (∃ C, codewordIn n M T C ∧ dist A C ≤
      (100 + 1204 * (pOneFactor n : ℝ) ^ 2) * (etaIn n M A + rhoIn n M T A)) ∧
    (etaIn n M A = 0 → rhoIn n M T A ≤ 1 / 100 →
      ∃ C, codewordIn n M T C ∧ dist A C ≤ 3 * rhoIn n M T A) := by
  have h := correction_in_image n (abstractSigns n v hErg) T law₀ shift
    (orbit_shift_preserves m n v hOrder hMass A)
    (orbitPullback m n v (hOrder := hOrder) (hDist := hDist) (hMass := hMass)
      (hErg := hErg) (A := A))
    hr (rootEvent m n v A)
  rw [pullback_root (m := m) (n := n) (v := v) (hOrder := hOrder) (hDist := hDist)
    (hMass := hMass) (hErg := hErg) (A := A)] at h
  exact h

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractCorrection
