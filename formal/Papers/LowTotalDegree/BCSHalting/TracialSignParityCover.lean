module

public import Papers.LowTotalDegree.BCSHalting.TracialEventUnion
public import Papers.LowTotalDegree.BCSHalting.TracialCenterHamming
import Mathlib.Tactic

/-! Algebraic coverage of a wrong parity by its three disagreement
events. The proof takes place inside the actual commuting tracial sign
group and does not assert independence or use a distributional proxy. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialSignParityCover

open Filter CenterSignRounding TracialHilbertAction TracialSignIndicators
open TracialCenterInvariantL2 TracialCenterCodeSeparation TracialCenterHamming

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "el" => signElement dim Ω Z
local notation "Neg" => fun a : Signs dim Ω Z => negative dim Ω (el a)
local notation "Cpos" => fun a : Signs dim Ω Z => (1 - Neg a)

theorem sign_neg_commute (a b : Signs dim Ω Z) : Commute (el a) (Neg b) := by
  have h := (Commute.one_right (el a)).sub_right (show Commute (el a) (el b) from by
    change el a * el b = el b * el a
    rw [← signElement_mul, ← signElement_mul, mul_comm a b])
  change el a * ((1 / 2 : ℂ) • (1 - el b)) = ((1 / 2 : ℂ) • (1 - el b)) * el a
  rw [mul_smul_comm, smul_mul_assoc, h.eq]

theorem sign_compl_commute (a b : Signs dim Ω Z) : Commute (el a) (Cpos b) :=
  (Commute.one_right (el a)).sub_right (sign_neg_commute dim Ω Z a b)

set_option maxHeartbeats 1000000 in
-- Expose the complex scalars in the bounded quotient.
theorem sign_fixes_compl (a : Signs dim Ω Z) : el a * Cpos a = Cpos a := by
  have hHalf : (1 / 2 : ℂ) • (1 : E dim Ω) + (1 / 2 : ℂ) • (1 : E dim Ω) = 1 := by
    rw [← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul]
  have hPos : Cpos a = (1 / 2 : ℂ) • (1 + el a) := by
    change 1 - (1 / 2 : ℂ) • (1 - el a) = _
    rw [smul_sub, smul_add]
    have hh : (1 : E dim Ω) - (1 / 2 : ℂ) • 1 = (1 / 2 : ℂ) • 1 :=
      sub_eq_iff_eq_add.mpr hHalf.symm
    calc
      _ = ((1 : E dim Ω) - (1 / 2 : ℂ) • 1) + (1 / 2 : ℂ) • el a := by abel
      _ = _ := by rw [hh]
  rw [hPos, mul_smul_comm, mul_add, mul_one, signElement_self, add_comm (el a) 1]

private theorem parity_algebra {R : Type*} [Ring R] (a b c x y z : R)
    (hca : c * x = x * c) (hcb : c * y = y * c) (hba : b * x = x * b)
    (ha : a * x = x) (hb : b * y = y) (hc : c * z = z) :
    (a * b * c) * (x * y * z) = x * y * z := by
  calc
    _ = a * b * ((c * x) * y * z) := by noncomm_ring
    _ = a * b * (x * ((c * y) * z)) := by rw [hca]; noncomm_ring
    _ = a * (b * x) * (y * (c * z)) := by rw [hcb]; noncomm_ring
    _ = (a * x) * ((b * y) * (c * z)) := by rw [hba]; noncomm_ring
    _ = _ := by rw [ha, hb, hc, mul_assoc]

theorem raw_parity_compl (a b c : Signs dim Ω Z) :
    (el a * el b * el c) * (Cpos a * Cpos b * Cpos c) =
      Cpos a * Cpos b * Cpos c :=
  parity_algebra _ _ _ _ _ _ (sign_compl_commute dim Ω Z c a).eq
    (sign_compl_commute dim Ω Z c b).eq (sign_compl_commute dim Ω Z b a).eq
    (sign_fixes_compl dim Ω Z a) (sign_fixes_compl dim Ω Z b) (sign_fixes_compl dim Ω Z c)

theorem parity_cover (a b c : Signs dim Ω Z) :
    Neg (a * b * c) * (Cpos a * Cpos b * Cpos c) = 0 := by
  let t := Cpos a * Cpos b * Cpos c
  have ht : el (a * b * c) * t = t := by
    rw [signElement_mul, signElement_mul]
    exact raw_parity_compl dim Ω Z a b c
  change ((1 / 2 : ℂ) • (1 - el (a * b * c))) * t = 0
  rw [smul_mul_assoc, sub_mul, one_mul, ht, sub_self, smul_zero]

set_option maxHeartbeats 800000 in
-- The mask and all three events are bounded tracial-limit elements.
theorem masked_parity_cover (a b c : Signs dim Ω Z) (m : E dim Ω)
    (hm : m * Neg (a * b * c) = m) :
    ((m * Cpos a) * Cpos b) * Cpos c = 0 := by
  let t := Cpos a * Cpos b * Cpos c
  have hP : Neg (a * b * c) * t = 0 := parity_cover dim Ω Z a b c
  calc
    _ = m * t := by unfold t; noncomm_ring
    _ = (m * Neg (a * b * c)) * t := congrArg (· * t) hm.symm
    _ = m * (Neg (a * b * c) * t) := mul_assoc _ _ _
    _ = _ := by rw [hP, mul_zero]

end Papers.LowTotalDegree.BCSHalting.TracialSignParityCover
