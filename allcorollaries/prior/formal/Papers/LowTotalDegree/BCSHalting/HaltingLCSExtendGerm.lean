module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Filter.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Algebraic germ spaces for a genuinely varying family of binary spaces.
The equivalence relation on sections is eventual equality, rather than a
metric relation or embedding in a fixed coefficient algebra. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendGerm

open Filter

variable {ι : Type*} (ω : Filter ι)
variable (D E : ι → Type*) [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]
  [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod 2) (E i)]

/-- Null sections for the algebraic germ. -/
def eventuallyZero : Submodule (ZMod 2) ((i : ι) → D i) where
  carrier := {f | ∀ᶠ i in ω, f i = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' {x y} hx hy := by
    filter_upwards [hx, hy] with i hi hj
    change x i + y i = 0
    rw [hi, hj, add_zero]
  smul_mem' c x hx := by
    filter_upwards [hx] with i hi
    change c • x i = 0
    rw [hi, smul_zero]

abbrev CoeffGerm := ((i : ι) → D i) ⧸ eventuallyZero ω D

def cls : ((i : ι) → D i) →ₗ[ZMod 2] CoeffGerm ω D := (eventuallyZero ω D).mkQ

theorem cls_surjective : Function.Surjective (cls ω D) := (eventuallyZero ω D).mkQ_surjective

theorem cls_zero (f : (i : ι) → D i) :
    cls ω D f = 0 ↔ ∀ᶠ i in ω, f i = 0 := Submodule.Quotient.mk_eq_zero _

theorem cls_eq_iff (f g : (i : ι) → D i) :
    cls ω D f = cls ω D g ↔ ∀ᶠ i in ω, f i = g i := by
  rw [← sub_eq_zero, ← map_sub, cls_zero]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i => sub_eq_zero)

variable (f : ∀ i, D i →ₗ[ZMod 2] E i)

def sectionMap : ((i : ι) → D i) →ₗ[ZMod 2] ((i : ι) → E i) where
  toFun a i := f i (a i)
  map_add' a b := funext fun i => map_add (f i) (a i) (b i)
  map_smul' c a := funext fun i => map_smul (f i) c (a i)

def mapGerm : CoeffGerm ω D →ₗ[ZMod 2] CoeffGerm ω E :=
  (eventuallyZero ω D).liftQ ((cls ω E).comp (sectionMap D E f)) (by
    intro a ha
    apply (cls_zero ω E (sectionMap D E f a)).mpr
    filter_upwards [ha] with i hi
    change f i (a i) = 0
    rw [hi, map_zero])

@[simp] theorem mapGerm_cls (a : ∀ i, D i) :
    mapGerm ω D E f (cls ω D a) = cls ω E (fun i => f i (a i)) := rfl

theorem mapGerm_injective (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (mapGerm ω D E f) := by
  intro a b h
  obtain ⟨x, rfl⟩ := cls_surjective ω D a
  obtain ⟨y, rfl⟩ := cls_surjective ω D b
  simp only [mapGerm_cls, cls_eq_iff] at h ⊢
  exact h.mono fun i hi => hf i hi

variable (b : ∀ i, D i →ₗ[ZMod 2] D i →ₗ[ZMod 2] E i)

def betaRight (a : ∀ i, D i) : CoeffGerm ω D →ₗ[ZMod 2] CoeffGerm ω E :=
  mapGerm ω D E fun i => b i (a i)

def rightLift : ((i : ι) → D i) →ₗ[ZMod 2] CoeffGerm ω D →ₗ[ZMod 2] CoeffGerm ω E where
  toFun := betaRight ω D E b
  map_add' a c := by
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := cls_surjective ω D w
    change cls ω E (fun i => b i ((a + c) i) (z i)) =
      cls ω E (fun i => b i (a i) (z i)) + cls ω E (fun i => b i (c i) (z i))
    rw [← map_add]
    congr 1
    funext i
    simp [Pi.add_apply]
  map_smul' r a := by
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := cls_surjective ω D w
    change cls ω E (fun i => b i ((r • a) i) (z i)) =
      r • cls ω E (fun i => b i (a i) (z i))
    rw [← map_smul]
    congr 1
    funext i
    simp [Pi.smul_apply]

/-- Coordinatewise bilinear products descend in both arguments. -/
def betaGerm : CoeffGerm ω D →ₗ[ZMod 2] CoeffGerm ω D →ₗ[ZMod 2] CoeffGerm ω E :=
  (eventuallyZero ω D).liftQ (rightLift ω D E b) (by
    intro a ha
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := cls_surjective ω D w
    change cls ω E (fun i => b i (a i) (z i)) = 0
    apply (cls_zero ω E _).2
    filter_upwards [ha] with i hi
    rw [hi, map_zero]
    rfl)

@[simp] theorem betaGerm_cls (a c : ∀ i, D i) :
    betaGerm ω D E b (cls ω D a) (cls ω D c) =
      cls ω E (fun i => b i (a i) (c i)) := rfl

theorem betaGerm_unit_left (unit : ∀ i, D i)
    (hu : ∀ i a, b i (unit i) a = f i a) (a : CoeffGerm ω D) :
    betaGerm ω D E b (cls ω D unit) a = mapGerm ω D E f a := by
  obtain ⟨x, rfl⟩ := cls_surjective ω D a
  simp [hu]

theorem betaGerm_unit_right (unit : ∀ i, D i)
    (hu : ∀ i a, b i a (unit i) = f i a) (a : CoeffGerm ω D) :
    betaGerm ω D E b a (cls ω D unit) = mapGerm ω D E f a := by
  obtain ⟨x, rfl⟩ := cls_surjective ω D a
  simp [hu]

theorem unit_survives (unit : ∀ i, D i) [NeBot ω] (hu : ∀ᶠ i in ω, unit i ≠ 0) :
    cls ω D unit ≠ 0 := by
  intro h
  have hc := (cls_zero ω D unit).1 h
  obtain ⟨i, hi, hni⟩ := (hc.and hu).exists
  exact hni hi

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendGerm
