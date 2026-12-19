module

public import Papers.LowTotalDegree.TupleNativeMIPREEval
import Mathlib.Tactic

/-! Every pinned MIPRE `PolyTimeFun` induces a genuine native polynomial-time
transducer between its exact serialized input and output encodings. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM MIPRE.Cost

private theorem nativeUnaryPow_polytime (e : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ e) encUnary encUnary := by
  induction e with
  | zero => exact ComputableInPolyTime.const 1
  | succ e ih =>
      simpa only [Nat.pow_succ] using ih.unary_mul' (ComputableInPolyTime.id' (encIn := encUnary))

theorem nativeUnaryPolynomial_polytime (P : Polynomial ℕ) :
    ComputableInPolyTime (fun n => P.eval n) encUnary encUnary := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval_add] using hP.unary_add' hQ
  | monomial e a =>
      simpa only [Polynomial.eval_monomial] using
        (ComputableInPolyTime.const a).unary_mul' (nativeUnaryPow_polytime e)

noncomputable def nativeMIPREPolyTimeRun (program : Prog) (clock : Polynomial ℕ)
    (word : List Bool) : Option (List Bool) :=
  nativeMIPREEval program (word,clock.eval word.length)

theorem nativeMIPREPolyTimeRun_polytime (program : Prog) (clock : Polynomial ℕ) :
    ComputableInPolyTime (nativeMIPREPolyTimeRun program clock) encBits (encOption encBits) :=
  (nativeMIPREEval_polytime program).comp ((ComputableInPolyTime.id' (encIn := encBits)).prod
    ((nativeUnaryPolynomial_polytime clock).comp ComputableInPolyTime.length_bits))

theorem nativeMIPREPolyTimeFun_exact {A B : Type} [SizedEncoding A] [SizedEncoding B]
    (F : PolyTimeFun A B) (a : A) :
    nativeMIPREPolyTimeRun F.code F.timeBound (encode a).toBits =
      some (encode (F a)).toBits := by
  obtain ⟨t, ht, hrun⟩ := F.computes a
  apply nativeMIPREEval_exact hrun
  simpa only [Data.length_toBits, esize] using ht

end Papers.LowTotalDegree.Tuple
