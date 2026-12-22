module

public import Papers.LowTotalDegree.BCSHalting.TracialConditionalExpectation
import Mathlib.Tactic

/-! Characterization and bimodule laws of the algebra-valued invariant
expectation. These use only faithfulness and the checked fixed-vector pairing. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialExpectationBimodule

open Filter TracialHilbertAction TracialQuotientAction TracialActionGeometry
open TracialConditionalExpectation TracialLimitFunctional
open TracialUnitaryQuotient (GroupQuotient)

variable {G : Type} [Monoid G] (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (hΩ : (Ω : Filter ℕ) ≤ atTop) (φ : G →* GroupQuotient (↑Ω : Filter ℕ) dim)

abbrev Inv (a : E dim Ω) : Prop :=
  ∀ g, exactAction dim (↑Ω : Filter ℕ) φ g a = a

theorem inv_mul {a b : E dim Ω} (ha : Inv dim Ω φ a) (hb : Inv dim Ω φ b) :
    Inv dim Ω φ (a * b) := by
  intro g
  exact ((exactAction dim (↑Ω : Filter ℕ) φ g).map_mul a b).trans
    (congrArg₂ (· * ·) (ha g) (hb g))

theorem inv_sub {a b : E dim Ω} (ha : Inv dim Ω φ a) (hb : Inv dim Ω φ b) :
    Inv dim Ω φ (a - b) := by
  intro g
  exact ((exactAction dim (↑Ω : Filter ℕ) φ g).map_sub a b).trans
    (congrArg₂ (· - ·) (ha g) (hb g))

theorem inv_star {a : E dim Ω} (ha : Inv dim Ω φ a) : Inv dim Ω φ (star a) := by
  intro g
  rw [exactAction_star, ha g]

set_option maxHeartbeats 800000 in
-- The trace and involution are those of the constructed bounded quotient.
/-- The trace pairing against every invariant uniquely specifies the
conditional expectation among invariant algebra elements. -/
theorem expectation_unique (a b : E dim Ω) (hb : Inv dim Ω φ b)
    (hPair : ∀ c : E dim Ω, Inv dim Ω φ c →
      traceFun dim Ω (star c * b) = traceFun dim Ω (star c * a)) :
    expectation dim Ω hΩ φ a = b := by
  let z := expectation dim Ω hΩ φ a - b
  have hz : Inv dim Ω φ z := inv_sub dim Ω φ (expectation_invariant dim Ω hΩ φ a) hb
  have h := expectation_pairing dim Ω hΩ φ a z hz
  have h' := hPair z hz
  have h0 : traceFun dim Ω (star z * z) = 0 := by
    change traceFun dim Ω (star z * (expectation dim Ω hΩ φ a - b)) = 0
    rw [mul_sub]
    have hSub (x y : E dim Ω) :
        traceFun dim Ω (x - y) = traceFun dim Ω x - traceFun dim Ω y :=
      (TracialHilbertCore.traceLinear dim Ω).map_sub x y
    rw [hSub, h, h', sub_self]
  exact sub_eq_zero.mp (trace_faithful dim Ω z (by rw [h0]; rfl))

theorem expectation_fixed (a : E dim Ω) (ha : Inv dim Ω φ a) :
    expectation dim Ω hΩ φ a = a :=
  expectation_unique dim Ω hΩ φ a a ha (fun _ _ => rfl)

theorem expectation_mul_left (a b : E dim Ω) (hb : Inv dim Ω φ b) :
    expectation dim Ω hΩ φ (b * a) = b * expectation dim Ω hΩ φ a := by
  apply expectation_unique dim Ω hΩ φ (b * a) _
    (inv_mul dim Ω φ hb (expectation_invariant dim Ω hΩ φ a))
  intro c hc
  have hb' := inv_star dim Ω φ hb
  have h := expectation_pairing dim Ω hΩ φ a (star b * c) (inv_mul dim Ω φ hb' hc)
  simpa only [star_mul, star_star, mul_assoc] using h

set_option maxHeartbeats 800000 in
-- Apply cyclicity of the trace in the actual tracial quotient.
theorem expectation_mul_right (a b : E dim Ω) (hb : Inv dim Ω φ b) :
    expectation dim Ω hΩ φ (a * b) = expectation dim Ω hΩ φ a * b := by
  apply expectation_unique dim Ω hΩ φ (a * b) _
    (inv_mul dim Ω φ (expectation_invariant dim Ω hΩ φ a) hb)
  intro c hc
  have hb' := inv_star dim Ω φ hb
  have h := expectation_pairing dim Ω hΩ φ a (c * star b) (inv_mul dim Ω φ hc hb')
  simp only [star_mul, star_star, mul_assoc] at h
  calc
    _ = traceFun dim Ω ((star c * expectation dim Ω hΩ φ a) * b) :=
      congrArg (traceFun dim Ω) (mul_assoc _ _ _).symm
    _ = traceFun dim Ω (b * (star c * expectation dim Ω hΩ φ a)) :=
      trace_mul_comm dim Ω _ _
    _ = traceFun dim Ω (b * (star c * a)) := h
    _ = traceFun dim Ω ((star c * a) * b) := trace_mul_comm dim Ω _ _
    _ = _ := congrArg (traceFun dim Ω) (mul_assoc _ _ _)

end Papers.LowTotalDegree.BCSHalting.TracialExpectationBimodule
