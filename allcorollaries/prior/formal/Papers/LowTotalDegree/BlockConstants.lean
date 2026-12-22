module

public import Papers.LowTotalDegree.EndToEnd
import Mathlib.Tactic

/-! The source's fixed-accuracy radius, boost length, and final constants. -/

@[expose] public section

namespace Papers.LowTotalDegree.EndToEnd

open Finset

/-- General-state exponent prefactor in Proposition 4.2. -/
def initialConstant (R : ℝ) : ℝ := 2 ^ 27 * (1 + R)

/-- The fixed-accuracy radius used by the boost. -/
noncomputable def accuracyRadius (R : ℝ) : ℝ :=
  ((1 / 384 : ℝ) / initialConstant R) ^ (16 : ℕ)

lemma initialConstant_pos {R : ℝ} (hR : 1 ≤ R) : 0 < initialConstant R := by
  unfold initialConstant
  positivity

lemma accuracyRadius_pos {R : ℝ} (hR : 1 ≤ R) : 0 < accuracyRadius R := by
  unfold accuracyRadius
  positivity [initialConstant_pos hR]

/-- The first estimate suffices to get the exact decoder accuracy required in Section 5. -/
lemma fixed_accuracy_of_initial {R δ e : ℝ} (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hr : δ ≤ accuracyRadius R) (h : e ≤ initialConstant R * δ ^ (1 / 16 : ℝ)) :
    e ≤ 1 / 384 := by
  let K := initialConstant R
  have hK : 0 < K := initialConstant_pos hR
  have hb : 0 ≤ (1 / 384 : ℝ) / K := by positivity
  have hp : accuracyRadius R ^ (1 / 16 : ℝ) = (1 / 384 : ℝ) / K := by
    unfold accuracyRadius K
    have hK0 : 0 ≤ (1 / 384 : ℝ) / initialConstant R := hb
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK0]
    norm_num
  calc
    _ ≤ initialConstant R * δ ^ (1 / 16 : ℝ) := h
    _ ≤ initialConstant R * accuracyRadius R ^ (1 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ hr (by norm_num)) hK.le
    _ = _ := by
      rw [hp]
      change K * ((1 / 384 : ℝ) / K) = _
      field_simp [hK.ne']

/-- The coefficient multiplying the original strategy loss after the boost. -/
noncomputable def boostConstant (R : ℝ) : ℝ :=
  Tensor.K1 (1 / 384) (accuracyRadius R) (Nat.find (Tensor.exists_k (accuracyRadius R)))

/-- The single constant in all three conclusions of the block theorem. -/
noncomputable def blockConstant (R : ℝ) : ℝ := 256 * (1 + boostConstant R)

section Legal

variable {X Sig : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]
  {C : Finset (X → Sig)} {μ : Finset X → ℝ} {χ R : ℝ}

omit [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig] in
lemma legal_word (P : {p // p ∈ C}) (S : Finset X) : Legal C S P.1 :=
  ⟨P.1, P.2, fun _ _ => rfl⟩

omit [Fintype Sig] in
/-- Local agreement on the subtype of global codewords needed by the projective finish. -/
lemma codeword_agreement (h : BlockHyp C μ χ R) (b : Finset X) (P Q : {p // p ∈ C})
    (hb : μ b ≠ 0) (hd : ∃ x ∈ b, P.1 x ≠ Q.1 x) :
    ((b.filter fun z => P.1 z = Q.1 z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1) :=
  h.agree b hb P.1 Q.1 (legal_word P b) (legal_word Q b) hd

omit [Fintype Sig] in
/-- Local agreement of a supported legal strategy answer with a global codeword. -/
lemma legal_answer_agreement (h : BlockHyp C μ χ R) {b : Finset X} {g : X → Sig}
    (P : {p // p ∈ C}) (hb : μ b ≠ 0) (hg : Legal C b g)
    (hd : ∃ x ∈ b, g x ≠ P.1 x) :
    ((b.filter fun z => g z = P.1 z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1) :=
  h.agree b hb g P.1 hg (legal_word P b) hd

end Legal

end Papers.LowTotalDegree.EndToEnd
