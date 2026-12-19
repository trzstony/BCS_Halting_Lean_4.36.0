/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the MIPRE-formalization LICENSE.
The assembly is adapted from MIPRE/TM/CookLevin/DecoupledProg.lean
and MIPRE/TM/CookLevin/Padded.lean.
-/
module

public import Papers.LowTotalDegree.TupleNativeMIPRELogResources
import Mathlib.Tactic

/-! The original padded compiler has its exact original acceptance relation
under the manuscript's ceiling-log input promise, with the original time bound. -/

@[expose] public section

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost

theorem esize_descInput_le_logValid (D : Prog) (n T Q σ : ℕ) (x y : BitStr)
    (hV : LogValid D n T Q σ x y) :
    esize (((D, n, T, Q, σ), x, y) : DescInput) ≤ 25 * LOf n T Q σ + 12 := by
  have h : esize (((D, n, T, Q, σ), x, y) : DescInput) =
      esize D + esize n + esize T + esize Q + esize σ + esize x + esize y + 6 := by
    simp only [esize_prod]
    omega
  have hn := esize_nat_le n
  have hT := esize_nat_le T
  have hQ := esize_nat_le Q
  have hσ := esize_nat_le σ
  have hQ' := size_le_self Q
  have hσ' := size_le_self σ
  have hx := esize_bitStr_le x
  have hy := esize_bitStr_le y
  have h1 := hV.size_le
  have h2 := hV.x_le
  have h3 := hV.y_le
  unfold LOf
  omega

end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Pad

open SAT Cost Desc

theorem describe_describes_logValid (D : Decider) (n T Q σ : ℕ) (x y : BitStr)
    (hV : LogValid D.prog n T Q σ x y) :
    (describe ((D.prog, n, T, Q, σ), x, y)).DescribesDecider
      (innerDim T σ) (innerDim T σ) D n x y T := by
  rw [describe_apply]
  have hT' : 2 * T ≤ 2 ^ lOf T := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · exact (lOf_spec T hT).1
  apply describes (answerWidth_le_innerDim T σ) (oldWidth_le_innerDim T σ)
    (innerDim_pos T σ) hT' _ (descFml5_inputsLt _ _ _ _ _ _ _ (lOf_le_mOf T σ))
  exact describes5 D (lOf T) T (eOf T σ) n x y hT'
    (lOf_le_mOf T σ) (one_le_mOf T σ) (four_T_le_m T σ) (T_le_Sof T σ)
    (fixedLen_of_logValid D.prog n T Q σ x y hV) (T_add_three_lt T σ)
    (fun ap bp hap hbp => runBound_le_two_pow_relaxed D.prog n T Q σ x y ap bp hV hap hbp)

theorem describe_size_le_logValid (D : Prog) (n T Q σ : ℕ) (x y : BitStr)
    (hV : LogValid D n T Q σ x y) :
    (describe ((D, n, T, Q, σ), x, y)).size ≤ roundUp gatePoly n T Q σ := by
  have h₁ := (size_le_esize _).trans (describe.esize_apply_le ((D, n, T, Q, σ), x, y))
  have h₂ := polynomial_eval_mono describe.timeBound
    (esize_descInput_le_logValid D n T Q σ x y hV)
  have he : describe.timeBound.eval (25 * LOf n T Q σ + 12) = gatePoly.eval (LOf n T Q σ) := by
    simp [gatePoly, Polynomial.eval_comp]
  exact ((h₁.trans h₂).trans (le_of_eq he)).trans (le_roundUp gatePoly n T Q σ)

end MIPRE.TM.CookLevin.Pad
