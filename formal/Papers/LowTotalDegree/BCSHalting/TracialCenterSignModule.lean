module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignRounding
public import Papers.LowTotalDegree.BCSHalting.TracialQuotientAction
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-! The actual finite center sign classes in the tracial quotient form a
binary module. A conjugation action preserving the internal real center
restricts to this module, by the verified sign-lifting theorem. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterSignModule

open Matrix Filter CenterSignRounding TracialMatrixQuotient
open TracialCenterSignRounding TracialQuotientAction
open TracialUnitaryQuotient (GroupQuotient)

variable {I G : Type} (dim : I → ℕ) (l : Filter I)
variable {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A : ∀ i, Atoms (J i) (Fin (dim i)))

def intPhase (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

theorem intPhase_add : ∀ a b : ZMod 2, intPhase (a + b) = intPhase a * intPhase b := by decide

theorem intPhase_zero : intPhase 0 = 1 := by decide

theorem intPhase_one : intPhase 1 = -1 := by decide

def phase (b : ZMod 2) : ℝ := intPhase b

theorem phase_add (a b : ZMod 2) : phase (a + b) = phase a * phase b := by
  simp only [phase, intPhase_add, Int.cast_mul]

theorem phase_zero : phase 0 = 1 := by simp [phase, intPhase_zero]

theorem phase_one : phase 1 = -1 := by simp [phase, intPhase_one]

theorem phase_sq (a : ZMod 2) : phase a ^ 2 = 1 := by
  rw [pow_two, ← phase_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, phase_zero]

def bitUnits (f : ∀ i, J i → ZMod 2) : TracialUnitaryQuotient.Seqs dim := fun i => by
  let v := form (A i) (fun j => phase (f i j))
  have hH : star v = v := form_hermitian (A i) _
  have hS : v * v = 1 := by
    rw [show v = form (A i) (fun j => phase (f i j)) from rfl,
      form_mul, ← form_one (A i)]
    congr 1
    funext j
    rw [← pow_two, phase_sq]
  exact ⟨v, by rw [Unitary.mem_iff, hH, hS]; exact ⟨rfl, rfl⟩⟩

theorem bitUnits_apply (f : ∀ i, J i → ZMod 2) (i : I) :
    (bitUnits dim A f i).val = form (A i) (fun j => phase (f i j)) := rfl

def signHom : Multiplicative (∀ i, J i → ZMod 2) →* GroupQuotient l dim where
  toFun f := TracialUnitaryQuotient.q l dim (bitUnits dim A f.toAdd)
  map_one' := by
    rw [← (TracialUnitaryQuotient.q l dim).map_one]
    congr 1
    funext i
    apply Subtype.ext
    change form (A i) (fun _ => phase 0) = 1
    rw [phase_zero, form_one]
  map_mul' a b := by
    rw [← (TracialUnitaryQuotient.q l dim).map_mul]
    congr 1
    funext i
    apply Subtype.ext
    change form (A i) (fun j => phase (a.toAdd i j + b.toAdd i j)) =
      form (A i) (fun j => phase (a.toAdd i j)) * form (A i) (fun j => phase (b.toAdd i j))
    simp only [form_mul, phase_add]

/-- The sign subgroup is formed from the actual coordinate bits. -/
def signSubgroup : Subgroup (GroupQuotient l dim) := (signHom dim l A).range

theorem sign_square {x : GroupQuotient l dim} (hx : x ∈ signSubgroup dim l A) :
    x * x = 1 := by
  obtain ⟨f, rfl⟩ := hx
  rw [← (signHom dim l A).map_mul, ← (signHom dim l A).map_one]
  congr 1
  apply Multiplicative.toAdd.injective
  funext i j
  change f.toAdd i j + f.toAdd i j = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

instance : CommGroup (signSubgroup dim l A) where
  mul_comm x y := by
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    obtain ⟨f, hf⟩ := x.property
    obtain ⟨g, hg⟩ := y.property
    rw [← hf, ← hg, ← (signHom dim l A).map_mul, ← (signHom dim l A).map_mul, mul_comm f g]
  toGroup := inferInstanceAs (Group (signSubgroup dim l A))

abbrev SignModule := Additive (signSubgroup dim l A)

instance : Module (ZMod 2) (SignModule dim l A) :=
  AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]
    apply Subtype.ext
    exact sign_square dim l A x.toMul.property)

theorem bitUnits_of_round (f : ∀ i, J i → ℝ) :
    bitUnits dim A (fun i j => if 0 ≤ f i j then 0 else 1) = signUnits dim A f := by
  funext i
  apply Subtype.ext
  change form (A i) (fun j => phase (if 0 ≤ f i j then 0 else 1)) =
    form (A i) (fun j => sign (f i j))
  congr 1
  funext j
  by_cases h : 0 ≤ f i j <;> simp only [sign, h, ite_true, ite_false, phase_zero, phase_one]

/-- A unitary in the tracial quotient with square one and a representative
in the actual internal real center belongs to the coordinate sign group. -/
theorem mem_signSubgroup_of_center (x : GroupQuotient l dim) (hx : x * x = 1)
    (Y : BSeq dim) (f : ∀ i, J i → ℝ) (hY : ∀ i, Y.val i = form (A i) (f i))
    (h : (embedUnits dim l x).val = q dim l Y) : x ∈ signSubgroup dim l A := by
  have hSq : q dim l Y * q dim l Y = 1 := by
    rw [← h]
    have hh : embedUnits dim l x * embedUnits dim l x = 1 :=
      ((embedUnits dim l).map_mul x x).symm.trans
        ((congrArg (embedUnits dim l) hx).trans (embedUnits dim l).map_one)
    exact congrArg Units.val hh
  have hLift := lift_center_involution dim l A Y f hY hSq
  let b (i : I) (j : J i) : ZMod 2 := if 0 ≤ f i j then 0 else 1
  refine ⟨Multiplicative.ofAdd b, embedUnits_injective dim l (Units.ext ?_)⟩
  change (embedUnits dim l (TracialUnitaryQuotient.q l dim (bitUnits dim A b))).val = _
  rw [show bitUnits dim A b = signUnits dim A f from bitUnits_of_round dim A f]
  rw [embedUnits_mk, h]
  exact hLift.symm

/-- If conjugation preserves the actual internal real center on signs,
it preserves the whole binary sign group. -/
theorem preserves_signs_of_center [Group G] (φ : G →* GroupQuotient l dim)
    (h : ∀ g x, x ∈ signSubgroup dim l A →
      ∃ (Y : BSeq dim) (f : ∀ i, J i → ℝ), (∀ i, Y.val i = form (A i) (f i)) ∧
        (embedUnits dim l (φ g * x * (φ g)⁻¹)).val = q dim l Y) :
    ∀ g x, x ∈ signSubgroup dim l A → φ g * x * (φ g)⁻¹ ∈ signSubgroup dim l A := by
  intro g x hx
  obtain ⟨Y, f, hf, hEq⟩ := h g x hx
  apply mem_signSubgroup_of_center dim l A _ _ Y f hf hEq
  have hs := sign_square dim l A hx
  calc
    _ = φ g * (x * x) * (φ g)⁻¹ := by group
    _ = 1 := by rw [hs, mul_one, mul_inv_cancel]

/-- The exact conjugation action restricted to the binary sign space. -/
def signAction [Group G] (φ : G →* GroupQuotient l dim)
    (h : ∀ g x, x ∈ signSubgroup dim l A → φ g * x * (φ g)⁻¹ ∈ signSubgroup dim l A) :
    G →* Module.End (ZMod 2) (SignModule dim l A) where
  toFun g := ({
    toFun x := Additive.ofMul ⟨φ g * x.toMul.val * (φ g)⁻¹, h g _ x.toMul.property⟩
    map_zero' := by
      apply Subtype.ext
      change φ g * 1 * (φ g)⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
    map_add' x y := by
      apply Subtype.ext
      change φ g * (x.toMul.val * y.toMul.val) * (φ g)⁻¹ =
        (φ g * x.toMul.val * (φ g)⁻¹) * (φ g * y.toMul.val * (φ g)⁻¹)
      group } : SignModule dim l A →+ SignModule dim l A).toZModLinearMap 2
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change φ 1 * x.toMul.val * (φ 1)⁻¹ = x.toMul.val
    rw [map_one, one_mul, inv_one, mul_one]
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change φ (g * k) * x.toMul.val * (φ (g * k))⁻¹ =
      φ g * (φ k * x.toMul.val * (φ k)⁻¹) * (φ g)⁻¹
    rw [map_mul]
    group

end Papers.LowTotalDegree.BCSHalting.TracialCenterSignModule
