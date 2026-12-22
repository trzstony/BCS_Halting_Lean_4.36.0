module

public import Lean

/-! Denominator-cleared numerical inequalities of main.tex §§2–3 and §9.
These use kernel reduction and make no claims about the corresponding operator premises. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

set_option maxRecDepth 4096 in
/-- For s=1/4096, 2 s⁻² (7/8)^160 < 1. -/
theorem coefficient_check_160 : 2 * 4096 ^ 2 * 7 ^ 160 < (8 : Nat) ^ 160 := by decide

set_option maxRecDepth 4096 in
/-- For s=1/4096, 3 (3/4)^160 + 300 s² < 1. -/
theorem defect_check_160 :
    3 * 3 ^ 160 * 4096 ^ 2 + 300 * 4 ^ 160 < (4 : Nat) ^ 160 * 4096 ^ 2 := by decide

/-- For s=1/4096, 640·160 s² < 1, allowing the extra one-unit mass-loss bound. -/
theorem check_mass_slack : 640 * 160 < (4096 : Nat) ^ 2 := by decide

/-- Bounds the distance from the checked list to its three-factor comparison list. -/
theorem outer_removal_slack :
    (13 : Nat) * 160 < 46 ^ 2 ∧
    100 * ((64 + 1 + 46) * 4096 + 4 * 160) < 3 * 4096 ^ 2 ∧
    100 * 28 < 4096 := by decide

/-- The lower bound in the four-copy argument is greater than 3/25. -/
theorem four_copy_slack : 25 * (4096 - 2 : Nat) ^ 2 > 24 * 4096 ^ 2 := by decide

/-- 220²+5501² ≤ 2²⁵ closes the ensemble estimate when 0 < κ ≤ 1. -/
theorem ensemble_closing_constant : 220 ^ 2 + 5501 ^ 2 ≤ (2 : Nat) ^ 25 := by decide

/-- The old table constant cannot be substituted for the sharper manuscript constant. -/
theorem prior_table_constant_too_large : (2 : Nat) ^ 122 < 3232 * 10 ^ 40 := by decide

/-- The cutoff 71/72 used by the semidecision procedure is strictly above 35/36. -/
theorem semidecision_gap_numerators : (35 : Nat) * 72 < 71 * 36 := by decide

end Papers.LowTotalDegree.BCSHalting
