module

public import Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient
public import Mathlib.Algebra.Ring.Aut
import Mathlib.Tactic

/-! Unitary metric classes embed into the units of the ambient tracial
matrix ring. Their inner actions are honest ring automorphisms. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialQuotientAction

open Filter TracialMatrixQuotient
open TracialUnitaryQuotient (GroupQuotient)

variable {ι G : Type} (dim : ι → ℕ) (ω : Filter ι)

def seqUnits : TracialUnitaryQuotient.Seqs dim →* (BSeq dim)ˣ where
  toFun A := {
    val := unitaryMatrix dim A
    inv := unitaryMatrix dim A⁻¹
    val_inv := Subtype.ext (funext fun i =>
      congrArg Subtype.val (mul_inv_cancel (A i)))
    inv_val := Subtype.ext (funext fun i =>
      congrArg Subtype.val (inv_mul_cancel (A i))) }
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

def quotientUnits : TracialUnitaryQuotient.Seqs dim →* (RingQuotient dim ω)ˣ :=
  (Units.map (q dim ω).toMonoidHom).comp (seqUnits dim)

theorem quotientUnits_eq_iff (A B : TracialUnitaryQuotient.Seqs dim) :
    quotientUnits dim ω A = quotientUnits dim ω B ↔
      TracialUnitaryQuotient.q ω dim A = TracialUnitaryQuotient.q ω dim B := by
  constructor
  · intro h
    exact (q_unitaryMatrix_eq_iff dim ω A B).1 (congrArg Units.val h)
  · intro h
    exact Units.ext ((q_unitaryMatrix_eq_iff dim ω A B).2 h)

def embedUnits : GroupQuotient ω dim →* (RingQuotient dim ω)ˣ :=
  QuotientGroup.lift _ (quotientUnits dim ω) (by
    intro A hA
    rw [MonoidHom.mem_ker, ← map_one (quotientUnits dim ω), quotientUnits_eq_iff, map_one]
    exact (TracialUnitaryQuotient.q_eq_one_iff ω dim A).2 hA)

theorem embedUnits_mk (A : TracialUnitaryQuotient.Seqs dim) :
    embedUnits dim ω (TracialUnitaryQuotient.q ω dim A) = quotientUnits dim ω A := rfl

theorem embedUnits_injective : Function.Injective (embedUnits dim ω) := by
  intro a b h
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective b
  exact (quotientUnits_eq_iff dim ω A B).1 h

variable {R : Type} [Ring R]

/-- Inner automorphisms use the same multiplication orientation as the
manuscript's conjugation. -/
def inner (u : Rˣ) : RingAut R where
  toFun a := (u : R) * a * (↑u⁻¹ : R)
  invFun a := (↑u⁻¹ : R) * a * (u : R)
  left_inv a := by
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  right_inv a := by
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  map_mul' a b := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_add' a b := by
    rw [mul_add, add_mul]

def innerHom : Rˣ →* RingAut R where
  toFun := inner
  map_one' := by
    ext a
    change 1 * a * 1 = a
    rw [one_mul, mul_one]
  map_mul' u v := by
    ext a
    change (↑(u * v) : R) * a * (↑(u * v)⁻¹ : R) =
      (↑u : R) * ((↑v : R) * a * (↑v⁻¹ : R)) * (↑u⁻¹ : R)
    rw [mul_inv_rev]
    simp only [Units.val_mul, mul_assoc]

/-- A representation in the metric quotient gives an exact action on
the ambient tracial ring by conjugation. -/
def exactAction [Monoid G] (φ : G →* GroupQuotient ω dim) :
    G →* RingAut (RingQuotient dim ω) :=
  innerHom.comp ((embedUnits dim ω).comp φ)

theorem exactAction_apply [Monoid G] (φ : G →* GroupQuotient ω dim)
    (g : G) (A : RingQuotient dim ω) :
    exactAction dim ω φ g A =
      (embedUnits dim ω (φ g)).val * A * (embedUnits dim ω (φ g)).inv := rfl

end Papers.LowTotalDegree.BCSHalting.TracialQuotientAction
