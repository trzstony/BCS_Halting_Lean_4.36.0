module

public import Papers.LowTotalDegree.TupleNativeMIPREPaddedDescriber
import Mathlib.Tactic

/-! The unary cap and public packet framing do not change the manuscript's
polynomial-in-bit-length complexity. The estimate uses the published
`LOf` size, not the numerical halting-time parameter. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM MIPRE MIPRE.Cost MIPRE.SAT
open MIPRE.TM.CookLevin MIPRE.TM.CookLevin.Pad MIPRE.TM.CookLevin.Desc
open Polynomial

theorem nativeMIPREPaddedPacket_size :
    ∃ P : Polynomial ℕ, ∀ (D : Prog) (n T Q σ : ℕ) (x y : BitStr),
      Valid D n T Q σ x y →
      (nativeMIPREWireCircuitInputEncoding
        ((nativeMIPREPaddedDescriberCap n T Q σ, (encode (D, n, T, Q, σ)).toBits), x, y)).length
        ≤ P.eval (LOf n T Q σ) := by
  obtain ⟨c, hc⟩ := innerDim_le
  let R := roundPoly Pad.gatePoly
  refine ⟨C (20 * c + 103) * X + C (20 * c + 72) + C 4 * R, ?_⟩
  intro D n T Q σ x y hV
  let d := LOf n T Q σ
  have hσ : Nat.size σ ≤ σ := Nat.size_le.mpr Nat.lt_two_pow_self
  have hd : Nat.size T + Nat.size σ + 1 ≤ d + 1 := by unfold d LOf; omega
  have hdim := (hc T σ).trans (Nat.mul_le_mul_left c hd)
  have hcap : nativeMIPREPaddedDescriberCap n T Q σ ≤ 5 * c * (d + 1) + 5 + R.eval d := by
    unfold nativeMIPREPaddedDescriberCap
    apply max_le
    · nlinarith
    · exact (roundUp_le Pad.gatePoly n T Q σ).trans (Nat.le_add_left _ _)
  have hwire := esize_descInput_le D n T Q σ x y hV
  change (encode ((D, n, T, Q, σ), x, y)).size ≤ 25 * d + 12 at hwire
  rw [encode_prod, Data.size_cons] at hwire
  have hh : (encode (D, n, T, Q, σ)).toBits.length ≤ 25 * d + 12 := by
    rw [Data.length_toBits]
    omega
  have hxy : 2 * x.length + y.length ≤ 3 * d := by
    have hx := hV.x_le
    have hy := hV.y_le
    unfold d LOf
    omega
  simp only [nativeMIPREWireCircuitInputEncoding, length_encPair, encUnary_apply,
    encBits_apply, List.length_replicate, eval_add, eval_mul, eval_C, eval_X]
  change 2 * (2 * nativeMIPREPaddedDescriberCap n T Q σ + 1 +
      (encode (D, n, T, Q, σ)).toBits.length) + 1 + (2 * x.length + 1 + y.length) ≤ _
  nlinarith

end Papers.LowTotalDegree.Tuple
