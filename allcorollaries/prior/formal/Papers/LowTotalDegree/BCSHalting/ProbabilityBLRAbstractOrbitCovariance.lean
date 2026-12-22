module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractOrbitLaw
import Mathlib.Tactic

/-! The literal left shift carries the actual invariant joint law, and
Boolean cylinder evaluation is equivariant with respect to that shift. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractOrbitCovariance

open Order Set MeasureTheory
open ProbabilityBLRAbstractCylinderBoolean ProbabilityBLRAbstractOrbitLaw
open scoped ENNReal symmDiff

variable {B G : Type} [BooleanAlgebra B]
local notation "Cylinder" => measurableCylinders (fun _ : G => Bool)

variable (b : G → B)

/-- Value of an event from its finite presentation. Injective Boolean
representation proves that the finite presentation chosen is immaterial. -/
def valueOf {S : Set (G → Bool)} (h : S ∈ Cylinder) : B :=
  evaluate b (measurableCylinders.finset h) (measurableCylinders.set h)

theorem repr_valueOf {S : Set (G → Bool)} (h : S ∈ Cylinder) :
    repr (valueOf b h) = (bits b) ⁻¹' S := by
  rw [valueOf, repr_evaluate, ← measurableCylinders.eq_cylinder h]

theorem valueOf_cylinder (I : Finset G) (S : Set (I → Bool)) (hs : MeasurableSet S) :
    valueOf b (cylinder_mem_measurableCylinders I S hs) = evaluate b I S := by
  apply repr_injective
  rw [repr_valueOf, repr_evaluate]

theorem law_valueOf (m : Mass B) {S : Set (G → Bool)} (h : S ∈ Cylinder) :
    law m b S = m.value (valueOf b h) := by
  conv_lhs => rw [measurableCylinders.eq_cylinder h]
  exact law_cylinder m b _ _ (measurableCylinders.measurableSet h)

theorem valueOf_bot : valueOf b (empty_mem_measurableCylinders (fun _ : G => Bool)) = ⊥ := by
  apply repr_injective
  rw [repr_bot, repr_valueOf, Set.preimage_empty]

theorem valueOf_top : valueOf b (univ_mem_measurableCylinders (fun _ : G => Bool)) = ⊤ := by
  apply repr_injective
  rw [repr_top, repr_valueOf, Set.preimage_univ]

theorem symmDiff_mem_cylinder {S T : Set (G → Bool)} (hS : S ∈ Cylinder) (hT : T ∈ Cylinder) :
    S ∆ T ∈ Cylinder :=
  union_mem_measurableCylinders (sdiff_mem_measurableCylinders hS hT)
    (sdiff_mem_measurableCylinders hT hS)

theorem valueOf_xor {S T : Set (G → Bool)} (hS : S ∈ Cylinder) (hT : T ∈ Cylinder) :
    valueOf b (symmDiff_mem_cylinder hS hT) = valueOf b hS ∆ valueOf b hT := by
  have hDiff (a d : B) : repr (a \ d) = repr a \ repr d := by
    rw [show a \ d = a ⊓ dᶜ from sdiff_eq, repr_inf, repr_compl]
    rfl
  apply repr_injective
  rw [repr_valueOf, Set.preimage_symmDiff]
  change ((bits b) ⁻¹' S) ∆ ((bits b) ⁻¹' T) =
    repr ((valueOf b hS \ valueOf b hT) ⊔ (valueOf b hT \ valueOf b hS))
  rw [repr_sup, hDiff, hDiff, repr_valueOf, repr_valueOf]
  rfl

variable [Group G]

/-- The shift dual to left multiplication of the orbit column index. -/
def shift : G →* Equiv.Perm (G → Bool) where
  toFun g :=
    { toFun := fun x i => x (g⁻¹ * i)
      invFun := fun x i => x (g * i)
      left_inv := by intro x; ext i; simp [← mul_assoc]
      right_inv := by intro x; ext i; simp [← mul_assoc] }
  map_one' := by ext x i; simp
  map_mul' g h := by
    ext x i
    change x ((g*h)⁻¹ * i) = x (h⁻¹ * (g⁻¹ * i))
    rw [mul_inv_rev, mul_assoc]

theorem shift_measurable (g : G) : Measurable (shift g) :=
  Measurable.of_eval (fun i => measurable_pi_apply (g⁻¹ * i))

theorem preimage_shift_cylinder (g : G) {S : Set (G → Bool)} (h : S ∈ Cylinder) :
    (shift g) ⁻¹' S ∈ Cylinder := by
  obtain ⟨J, Q, hQ, rfl⟩ := (mem_measurableCylinders _).mp h
  let e : G ↪ G := (Equiv.mulLeft g⁻¹).toEmbedding
  let I := J.map e
  let r : (I → Bool) → J → Bool := fun x j =>
    x ⟨e j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
  have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply _
  have he : (shift g) ⁻¹' cylinder J Q = cylinder I (r ⁻¹' Q) := by ext x; rfl
  rw [he]
  exact cylinder_mem_measurableCylinders _ _ (hr hQ)

omit [Group G] in
private theorem evaluate_map (e : B ≃o B) (I : Finset G) (S : Set (I → Bool)) :
    evaluate (e ∘ b) I S = e (evaluate b I S) := by
  classical
  unfold evaluate
  rw [map_finset_sup]
  congr 1
  funext q
  dsimp only [Function.comp_apply]
  rw [map_finset_inf]
  congr 1
  funext i
  by_cases hq : q i = true <;> simp [hq, Function.comp_apply]

omit [Group G] in
theorem valueOf_map (e : B ≃o B) {S : Set (G → Bool)} (h : S ∈ Cylinder) :
    valueOf (e ∘ b) h = e (valueOf b h) :=
  evaluate_map b e _ _

theorem valueOf_shift (g : G) (e : B ≃o B)
    (he : ∀ i, b (g⁻¹ * i) = e (b i)) {S : Set (G → Bool)} (h : S ∈ Cylinder) :
    valueOf b (preimage_shift_cylinder g h) = e (valueOf b h) := by
  rw [← valueOf_map b e h]
  apply repr_injective
  rw [repr_valueOf, repr_valueOf, Set.preimage_preimage]
  have heval : (fun i => b (g⁻¹ * i)) = e ∘ b := funext he
  change (bits (fun i => b (g⁻¹ * i))) ⁻¹' S = bits (e ∘ b) ⁻¹' S
  rw [heval]

theorem shift_preserves (m : Mass B) (g : G) (e : B ≃o B)
    (he : ∀ i, b (g⁻¹ * i) = e (b i)) (hm : ∀ a, m.value (e a) = m.value a) :
    MeasurePreserving (shift g) (law m b) (law m b) := by
  refine ⟨shift_measurable g, ?_⟩
  refine ext_of_generate_finite Cylinder generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun S hS => ?_) (by simp)
  rw [Measure.map_apply (shift_measurable g) (MeasurableSet.of_mem_measurableCylinders hS),
    law_valueOf b m (preimage_shift_cylinder g hS), valueOf_shift b g e he hS, hm,
    law_valueOf b m hS]

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractOrbitCovariance
