module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignModule
public import Papers.LowTotalDegree.BCSHalting.CorrectedCodeMatrixAction
import Mathlib.Tactic

/-! The §7 ring action and kill/detect conditions, composed with the
actual signs of the tracial quotient. The only analytical input here is
the internal real-center representation of all conjugated signs; the
conjugation, sign quotient, and exact ring laws are already derived. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCorrectedCode

open Filter CenterSignRounding TracialMatrixQuotient TracialQuotientAction
open TracialCenterSignModule CorrectedCodeRootAction CorrectedCodeMatrixAction
open TracialUnitaryQuotient (GroupQuotient)

variable {I Rows B : Type} (dim : I → ℕ) (l : Filter I)
variable {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A : ∀ i, Atoms (J i) (Fin (dim i)))
variable [Fintype Rows] [DecidableEq Rows] [Ring B]
variable (φ : elementary Rows B →* GroupQuotient l dim)

/-- Coordinate representatives of conjugated signs in the actual
internal real center. This is the relevant conclusion of §6. -/
def CenterCondition : Prop :=
  ∀ g x, x ∈ signSubgroup dim l A →
    ∃ (Y : BSeq dim) (f : ∀ i, J i → ℝ), (∀ i, Y.val i = form (A i) (f i)) ∧
      (embedUnits dim l (φ g * x * (φ g)⁻¹)).val = q dim l Y

def linearAction (h : CenterCondition dim l A φ) :
    elementary Rows B →* Module.End (ZMod 2) (SignModule dim l A) :=
  signAction dim l A φ (preserves_signs_of_center dim l A φ h)

theorem linearAction_apply (h : CenterCondition dim l A φ)
    (g : elementary Rows B) (x : SignModule dim l A) :
    ((linearAction dim l A φ h g x).toMul).val =
      φ g * x.toMul.val * (φ g)⁻¹ := rfl

def tracialRoots (h : CenterCondition dim l A φ) (hCard : 4 ≤ Fintype.card Rows) :
    Roots Rows B (SignModule dim l A) :=
  roots (linearAction dim l A φ h) hCard

/-- The concrete corrected-code representation into genuine endomorphisms
of the extracted binary code, with the coefficient ring unchanged. -/
def tracialRepresentation (h : CenterCondition dim l A φ) (hCard : 4 ≤ Fintype.card Rows) :
    B →+* Module.End (ZMod 2) (code (tracialRoots dim l A φ h hCard)) :=
  representation (tracialRoots dim l A φ h hCard)

/-- Triviality of a marked elementary generator in the tracial quotient
is sufficient to kill that coefficient on the corrected code. -/
theorem tracialRepresentation_kill (h : CenterCondition dim l A φ)
    (hCard : 4 ≤ Fintype.card Rows) (a : B) {i j : Rows} (hij : i ≠ j)
    (hTriv : φ (root i j hij a) = 1) : tracialRepresentation dim l A φ h hCard a = 0 := by
  apply representation_kill (tracialRoots dim l A φ h hCard) a hij
  intro x
  change (roots (linearAction dim l A φ h) hCard).act i j a x = x
  rw [roots_apply (linearAction dim l A φ h) hCard i j hij]
  apply Subtype.ext
  change ((linearAction dim l A φ h (root i j hij a) x).toMul).val = x.toMul.val
  rw [linearAction_apply, hTriv, one_mul, inv_one, mul_one]

/-- A detected change at the distinguished tracial root certifies the
nonzero coefficient operator on the corrected code. -/
theorem tracialRepresentation_detect (h : CenterCondition dim l A φ)
    (hCard : 4 ≤ Fintype.card Rows) (a : B)
    (u : code (tracialRoots dim l A φ h hCard)) {i j : Rows} (hij : i ≠ j)
    (hDetect : let x := (evaluate (tracialRoots dim l A φ h hCard) j u).toMul.val
      φ (root i j hij a) * x * (φ (root i j hij a))⁻¹ ≠ x) :
    tracialRepresentation dim l A φ h hCard a ≠ 0 := by
  apply representation_detect (tracialRoots dim l A φ h hCard) a u hij
  intro hh
  change (roots (linearAction dim l A φ h) hCard).act i j a _ = _ at hh
  rw [roots_apply (linearAction dim l A φ h) hCard i j hij] at hh
  have hm := congrArg (fun x : SignModule dim l A => x.toMul.val) hh
  rw [linearAction_apply] at hm
  exact hDetect hm

end Papers.LowTotalDegree.BCSHalting.TracialCorrectedCode
