module

public import Papers.LowTotalDegree.BCSHalting.TracialQuotientAction
public import Papers.LowTotalDegree.BCSHalting.TracialLimitFunctional
import Mathlib.Tactic

/-! Exact commutants and actions retain their concrete normalized
Hilbert–Schmidt descriptions in the tracial quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialActionGeometry

open Filter Topology Matrix TracialMatrixQuotient TracialQuotientStar
open TracialQuotientAction TracialLimitFunctional
open TracialUnitaryQuotient (GroupQuotient)

variable {ι G : Type} (dim : ι → ℕ) (ω : Filter ι)

theorem commute_iff_vanishing (A B : BSeq dim) :
    Commute (q dim ω A) (q dim ω B) ↔
      Tendsto (fun i => norm₂ dim i (A.val i * B.val i - B.val i * A.val i)) ω (𝓝 0) := by
  change q dim ω A * q dim ω B = q dim ω B * q dim ω A ↔ _
  rw [← (q dim ω).map_mul, ← (q dim ω).map_mul]
  exact q_eq_iff dim ω (A * B) (B * A)

theorem inner_fixed_iff_commute {R : Type} [Ring R] (u : Rˣ) (a : R) :
    inner u a = a ↔ Commute u.val a := by
  change (u : R) * a * (↑u⁻¹ : R) = a ↔ (u : R) * a = a * (u : R)
  constructor
  · intro h
    have h' := congrArg (· * (u : R)) h
    rwa [mul_assoc ((u : R) * a), Units.inv_mul, mul_one] at h'
  · intro h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

theorem exactAction_mk_apply (A : TracialUnitaryQuotient.Seqs dim) (B : BSeq dim) :
    inner (embedUnits dim ω (TracialUnitaryQuotient.q ω dim A)) (q dim ω B) =
      q dim ω (unitaryMatrix dim A * B * unitaryMatrix dim A⁻¹) := by
  rw [embedUnits_mk]
  rfl

theorem exactAction_mk_fixed (A : TracialUnitaryQuotient.Seqs dim) (B : BSeq dim) :
    inner (embedUnits dim ω (TracialUnitaryQuotient.q ω dim A)) (q dim ω B) = q dim ω B ↔
      Tendsto (fun i =>
        norm₂ dim i ((A i).val * B.val i - B.val i * (A i).val)) ω (𝓝 0) := by
  rw [inner_fixed_iff_commute, embedUnits_mk]
  exact commute_iff_vanishing dim ω (unitaryMatrix dim A) B

theorem trace_inner (u : (RingQuotient dim ω)ˣ) (a : RingQuotient dim ω)
    (F : RingQuotient dim ω → ℂ) (hF : ∀ x y, F (x * y) = F (y * x)) :
    F (inner u a) = F a := by
  change F ((u : RingQuotient dim ω) * a * ↑u⁻¹) = F a
  rw [hF ((u : RingQuotient dim ω) * a), Units.inv_mul_cancel_left]

theorem embedUnits_star (g : GroupQuotient ω dim) :
    star (embedUnits dim ω g).val = (embedUnits dim ω g).inv := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  change star (embedUnits dim ω (TracialUnitaryQuotient.q ω dim A)).val = _
  rw [embedUnits_mk]
  change star (q dim ω (unitaryMatrix dim A)) = q dim ω (unitaryMatrix dim A⁻¹)
  rw [star_q]
  rfl

theorem exactAction_star [Monoid G] (φ : G →* GroupQuotient ω dim)
    (g : G) (a : RingQuotient dim ω) :
    exactAction dim ω φ g (star a) = star (exactAction dim ω φ g a) := by
  let u := embedUnits dim ω (φ g)
  have h : star u.val = u.inv := embedUnits_star dim ω (φ g)
  have hinv : star u.inv = u.val := by rw [← h, star_star]
  rw [exactAction_apply, exactAction_apply]
  change u.val * star a * u.inv = star (u.val * a * u.inv)
  rw [star_mul, star_mul, hinv, h, mul_assoc]

/-- Exact conjugation preserves the limiting trace. This version is
written directly in terms of the corresponding units. -/
theorem trace_unit_conjugation (Ω : Ultrafilter ι) (u : (RingQuotient dim Ω)ˣ)
    (a : RingQuotient dim Ω) :
    traceFun dim Ω (u.val * a * u.inv) = traceFun dim Ω a := by
  have h := trace_mul_comm dim Ω (u.val * a) (↑u⁻¹ : RingQuotient dim Ω)
  rw [Units.inv_mul_cancel_left] at h
  exact h

end Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
