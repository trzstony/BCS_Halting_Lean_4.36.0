module

public import Papers.LowTotalDegree.JointClosing
import Mathlib.Tactic

/-!
# Powers of the intervening channel
The trace defect and the spectral comparison for powers in Section 4 of the revised label-free
note. The trace argument needs subunitality and adjoint symmetry, not a spectral assumption.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset ChoiMap
open scoped ComplexOrder

section Trace

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "CM" => Matrix (n × n) (n × n) ℂ

private lemma trace_le_of_adm_sa {D : CM} (hD : D.PosSemidef) (hA : IsSA D) (h1 : Adm D)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (ofChoi D X).trace.re ≤ X.trace.re := by
  have hp : (ofChoi D 1).PosSemidef := isPositiveMap_ofChoi hD 1 PosSemidef.one
  have he := isHSSelfAdjoint_of_isSA hA 1 X
  rw [conjTranspose_one, one_mul, hp.isHermitian.eq] at he
  rw [he]
  simpa only [one_mul] using re_trace_mul_mono' hX h1

/-- Iterating a subunital self-adjoint CP map loses at most one copy of its initial trace
defect per application. The bound holds without assuming an eigenvalue estimate. -/
theorem transfer_trace_defect [Nonempty n] {D : CM} (hD : D.PosSemidef) (hA : IsSA D) (h1 : Adm D)
    (r : ℕ) :
    (1 - ofChoi (compPow D r) 1).trace.re ≤ (r : ℝ) * (1 - ofChoi D 1).trace.re := by
  induction r with
  | zero => rw [ofChoi_compPow]; simp
  | succ r ih =>
    have hf := trace_le_of_adm_sa hD hA h1 (hX := compPow_adm hD h1 r)
    have he : 1 - ofChoi (compPow D (r + 1)) 1 =
        (1 - ofChoi D 1) + ofChoi D (1 - ofChoi (compPow D r) 1) := by
      rw [compPow, ofChoi_comp, LinearMap.comp_apply, map_sub]
      abel
    rw [he, trace_add, Complex.add_re, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add (hf.trans ih) le_rfl

/-- Normalized version of the trace-defect bound. -/
theorem transfer_mass_defect [Nonempty n] {D : CM} (hD : D.PosSemidef) (hA : IsSA D)
    (h1 : Adm D)
    (r : ℕ) :
    1 - mass (compPow D r) ≤ (r : ℝ) * (1 - mass D) := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h := div_le_div_of_nonneg_right (transfer_trace_defect hD hA h1 r) hn.le
  simp only [trace_sub, Complex.sub_re, trace_one,
    Complex.natCast_re, sub_div, div_self hn.ne', mul_div_assoc] at h
  exact h

end Trace

section Spectral

variable {m : Type*} [Fintype m] [DecidableEq m] {X : Matrix m m ℂ}

lemma Spec.fc_pow_of_id (hX : X.IsHermitian) (r : ℕ) :
    Spec.fc hX (fun x => x ^ r) = X ^ r := by
  induction r with
  | zero => simpa only [pow_zero] using Spec.fc_one hX
  | succ r ih =>
    rw [pow_succ]
    simp_rw [pow_succ]
    rw [← Spec.fc_mul, ih]
    rw [Spec.fc_id' hX]

/-- On the matrix Hilbert space, a positive contraction satisfies
`I - X^r ⪯ r (I - X)`. This estimate is in Hilbert-space order, not CP order. -/
theorem transfer_pow_order (hp : X.PosSemidef) (h1 : (1 - X).PosSemidef) (r : ℕ) :
    (((r : ℝ) : ℂ) • (1 - X) - (1 - X ^ r)).PosSemidef := by
  have hX := hp.isHermitian
  have he : ((r : ℝ) : ℂ) • (1 - X) - (1 - X ^ r) =
      Spec.fc hX (fun x => r * (1 - x) - (1 - x ^ r)) := by
    rw [Spec.fc_sub, Spec.fc_smul, Spec.fc_sub, Spec.fc_sub, Spec.fc_one,
      Spec.fc_id', Spec.fc_pow_of_id]
  rw [he]
  apply Spec.fc_psd hX
  intro k
  have h0 := Spec.ev_nonneg hX hp k
  have hle := Spec.ev_le hX (c := 1) (by simpa using h1) k
  exact sub_nonneg.mpr (one_sub_pow_le h0 hle r)

end Spectral

end Papers.LowTotalDegree.Joint
