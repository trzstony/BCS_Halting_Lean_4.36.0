module

public import Papers.LowTotalDegree.BCSHalting.TracialFiniteSignLimit
public import Papers.LowTotalDegree.BCSHalting.TracialInvariantSignCorrection
import Mathlib.Tactic

/-! The actual rounding map on coordinate atom signs computes
conjugation in the tracial quotient for any available unitary sequence.
The sequence can vary with any growing local gate list. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialRoundedSignAction

open Filter Matrix CenterSignRounding TracialMatrixQuotient TracialCenterInvariantL2
open TracialCenterSignModule TracialCenterSignRounding TracialFiniteSignLimit
open TracialInvariantSignCorrection TracialQuotientAction
open TracialUnitaryQuotient (GroupQuotient)

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

theorem point_zero : point dim Ω Z (0 : ∀ i, J i → ZMod 2) = 1 := by
  apply Subtype.ext
  exact (signHom dim (Ω : Filter ℕ) Z).map_one

theorem point_surjective : Function.Surjective (point dim Ω Z) := by
  intro s
  obtain ⟨a, ha⟩ := s.property
  exact ⟨a.toAdd, Subtype.ext ha⟩

def roundBits (i : ℕ) (X : M dim i) (j : J i) : ZMod 2 :=
  if 0 ≤ coeff (Z i) X j then 0 else 1

def coordUnits (i : ℕ) (a : J i → ZMod 2) :
    unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ) :=
  bitUnits dim Z (fun k => if hk : k = i then hk ▸ a else 0) i

theorem coordUnits_val (i : ℕ) (a : J i → ZMod 2) :
    (coordUnits dim Z i a).val = form (Z i) (fun j => phase (a j)) := by
  simp [coordUnits, bitUnits_apply]

theorem coordUnits_eq (a : ∀ i, J i → ZMod 2) (i : ℕ) :
    coordUnits dim Z i (a i) = bitUnits dim Z a i := by
  apply Subtype.ext
  rw [coordUnits_val, bitUnits_apply]

def roundAction (i : ℕ) (U : unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
    (a : J i → ZMod 2) : J i → ZMod 2 :=
  roundBits dim Z i ((U * coordUnits dim Z i a * U⁻¹).val)

theorem roundBits_units (X : TracialUnitaryQuotient.Seqs dim) :
    bitUnits dim Z (fun i => roundBits dim Z i (X i).val) = roundedUnits dim Z X := by
  unfold roundBits
  rw [bitUnits_of_round]
  rfl

set_option maxHeartbeats 1250000 in
-- A sign representative itself supplies the real-center equality needed for rounding.
theorem point_roundAction {G : Type} [Group G]
    (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns dim Ω Z φ) (g : G)
    (U : TracialUnitaryQuotient.Seqs dim)
    (hU : TracialUnitaryQuotient.q (Ω : Filter ℕ) dim U = φ g)
    (a : ∀ i, J i → ZMod 2) :
    point dim Ω Z (fun i => roundAction dim Z i (U i) (a i)) =
      conjugateSign dim Ω Z φ hPres g (point dim Ω Z a) := by
  let X : TracialUnitaryQuotient.Seqs dim := U * bitUnits dim Z a * U⁻¹
  let s := conjugateSign dim Ω Z φ hPres g (point dim Ω Z a)
  obtain ⟨b, hb⟩ := point_surjective dim Ω Z s
  have hX : TracialUnitaryQuotient.q (Ω : Filter ℕ) dim X = s.val := by
    rw [show X = U * bitUnits dim Z a * U⁻¹ from rfl, map_mul, map_mul, map_inv, hU]
    rfl
  have hY : q dim Ω (unitaryMatrix dim X) = q dim Ω (unitaryMatrix dim (bitUnits dim Z b)) := by
    calc
      _ = (embedUnits dim (Ω : Filter ℕ) (TracialUnitaryQuotient.q Ω dim X)).val :=
        (congrArg Units.val (embedUnits_mk dim (Ω : Filter ℕ) X)).symm
      _ = signElement dim Ω Z s := by rw [hX]; rfl
      _ = _ := by rw [← hb, point_el]
  have hRound := rounded_eq_of_center_representative dim Ω Z X
    (unitaryMatrix dim (bitUnits dim Z b)) (fun i j => phase (b i j))
    (fun _ => rfl) hY
  have hBits : bitUnits dim Z (fun i => roundAction dim Z i (U i) (a i)) =
      roundedUnits dim Z X := by
    rw [← roundBits_units]
    congr 1
    funext i
    unfold roundAction
    rw [coordUnits_eq]
    rfl
  apply Subtype.ext
  change TracialUnitaryQuotient.q (Ω : Filter ℕ) dim
    (bitUnits dim Z (fun i => roundAction dim Z i (U i) (a i))) = s.val
  rw [hBits, ← hX]
  apply embedUnits_injective dim Ω
  apply Units.ext
  rw [embedUnits_mk, embedUnits_mk]
  exact hRound.symm


theorem roundAction_zero (i : ℕ) (U : unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ)) :
    roundAction dim Z i U 0 = 0 := by
  have h : coordUnits dim Z i 0 = 1 := by
    apply Subtype.ext
    rw [coordUnits_val]
    simp only [Pi.zero_apply, phase_zero]
    exact form_one (Z i)
  funext j
  unfold roundAction
  rw [h, mul_one, mul_inv_cancel]
  unfold roundBits
  have hCoeff : 0 ≤ coeff (Z i) (1 : M dim i) j := by
    unfold coeff
    rw [mul_one]
    exact div_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
  exact ite_eq_left hCoeff

end Papers.LowTotalDegree.BCSHalting.TracialRoundedSignAction
