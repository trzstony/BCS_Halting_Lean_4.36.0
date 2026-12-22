module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Algebra.Order.Ring.Idempotent
import Mathlib.Tactic

/-! Countable joins in the actual projection algebra of a concrete
commutative von Neumann algebra. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAmbientProjections

open Set ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)

local notation "Op" => H →L[ℂ] H

/-- Commutativity of the inherited multiplication, without replacing the
ring on the underlying operator algebra. -/
def IsCommutative : Prop := ∀ a b : M, a * b = b * a

variable [Fact (IsCommutative M)]

instance commRing : CommRing M :=
  { (inferInstance : Ring M) with mul_comm := Fact.out (p := IsCommutative M) }

abbrev Proj := {p : M // IsIdempotentElem p}

/-- The Boolean projection order, independent of any ambient operator order. -/
@[instance_reducible]
def projectionBoolean : BooleanAlgebra (Proj M) := inferInstance

def operator (p : Proj M) : Op := p.val.val

theorem operator_idempotent (p : Proj M) : IsIdempotentElem (operator M p) :=
  congrArg Subtype.val p.property

/-- A normal idempotent in the commutative operator algebra is self-adjoint. -/
theorem operator_starProjection (p : Proj M) : IsStarProjection (operator M p) := by
  let x := operator M p
  have hx : x * x = x := operator_idempotent M p
  have hComm : x * star x = star x * x :=
    congrArg Subtype.val (mul_comm p.val (star p.val) : p.val * star p.val = star p.val * p.val)
  have hK : x * (1 - x) = 0 := by rw [mul_sub, mul_one, hx, sub_self]
  let k := star x * (1 - x)
  have h0 : star k * k = 0 := by
    calc
      star k * k = star (1 - x) * ((x * star x) * (1 - x)) := by
        simp only [k, star_mul, star_star, mul_assoc]
      _ = 0 := by rw [hComm, mul_assoc (star x), hK, mul_zero, mul_zero]
  have hnorm := CStarRing.norm_star_mul_self (x := k)
  rw [h0, norm_zero, ← sq] at hnorm
  have hz : k = 0 := norm_eq_zero.mp ((sq_eq_zero_iff).mp hnorm.symm)
  have he : star x = star x * x := by
    change star x * (1 - x) = 0 at hz
    rw [mul_sub, mul_one] at hz
    exact sub_eq_zero.mp hz
  have hs : x = star x * x := by
    simpa only [star_star, star_mul] using congrArg star he
  exact ⟨hx, he.trans hs.symm⟩

def ofOperator (p : Op) (hp : IsStarProjection p) (hM : p ∈ M) : Proj M :=
  ⟨⟨p, hM⟩, Subtype.ext hp.isIdempotentElem⟩

theorem operator_mul_comm (p q : Proj M) :
    operator M p * operator M q = operator M q * operator M p :=
  congrArg Subtype.val (mul_comm p.val q.val)

theorem le_iff_range (p q : Proj M) :
    p ≤ q ↔ ((operator M p : Op) : H →ₗ[ℂ] H).range ≤
      ((operator M q : Op) : H →ₗ[ℂ] H).range := by
  change p.val * q.val = p.val ↔ _
  have hq : IsIdempotentElem ((operator M q : Op) : H →ₗ[ℂ] H) :=
    ContinuousLinearMap.IsIdempotentElem.toLinearMap (operator_idempotent M q)
  have hh := LinearMap.IsIdempotentElem.comp_eq_right_iff hq
    ((operator M p : Op) : H →ₗ[ℂ] H)
  change ((operator M q * operator M p : Op) : H →ₗ[ℂ] H) =
    ((operator M p : Op) : H →ₗ[ℂ] H) ↔ _ at hh
  rw [operator_mul_comm M q p] at hh
  refine ⟨fun he => hh.mp ?_, fun hr => ?_⟩
  · exact congrArg (fun a : M => (a.val : H →ₗ[ℂ] H)) he
  · apply Subtype.ext
    ext x
    exact DFunLike.congr_fun (hh.mpr hr) x

def joinedRange (f : ℕ → Proj M) : Submodule ℂ H :=
  (⨆ i, ((operator M (f i) : Op) : H →ₗ[ℂ] H).range).topologicalClosure

instance joinedRange_hasProjection (f : ℕ → Proj M) :
    (joinedRange M f).HasOrthogonalProjection := by
  let _ : CompleteSpace (joinedRange M f) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

theorem joinedProjection_mem (f : ℕ → Proj M) :
    (joinedRange M f).starProjection ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).2
  intro y hy
  rw [Submodule.range_starProjection]
  apply Submodule.topologicalClosure_mem_invtSubmodule
  rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_iSup]
  apply iSup_le
  intro i
  have h := (VonNeumannAlgebra.IsStarProjection.mem_iff
    (operator_starProjection M (f i)) M).1 (f i).val.property y hy
  rw [Module.End.mem_invtSubmodule_iff_map_le] at h
  exact h.trans (le_iSup (fun j => ((operator M (f j) : Op) : H →ₗ[ℂ] H).range) i)

def projectionJoin (f : ℕ → Proj M) : Proj M :=
  ofOperator M (joinedRange M f).starProjection isStarProjection_starProjection
    (joinedProjection_mem M f)

/-- The least upper bound is the orthogonal projection onto the closed span
of the ranges, proved in the concrete algebra rather than postulated. -/
theorem projectionJoin_isLUB (f : ℕ → Proj M) :
    IsLUB (Set.range f) (projectionJoin M f) := by
  have hR : ((operator M (projectionJoin M f) : Op) : H →ₗ[ℂ] H).range = joinedRange M f :=
    Submodule.range_starProjection _
  constructor
  · rintro _ ⟨i, rfl⟩
    rw [le_iff_range, hR]
    exact (le_iSup (fun j => ((operator M (f j) : Op) : H →ₗ[ℂ] H).range) i).trans
      (Submodule.le_topologicalClosure _)
  · intro p hp
    rw [le_iff_range, hR]
    refine Submodule.topologicalClosure_minimal _ ?_
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range (operator_idempotent M p))
    exact iSup_le fun i => (le_iff_range M (f i) p).mp (hp (mem_range_self i))

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAmbientProjections
