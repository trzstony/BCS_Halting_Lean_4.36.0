module

public import Papers.LowTotalDegree.TupleBooleanCertificate
import Mathlib.Tactic

/-! Arithmetization of the fan-in-two gate check: the three input/output slots
are interpolated before substitution, so repeated wires are permitted, and
the degree bound remains exactly three per gate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial Cslib.BitString

variable {I F : Type*} [Field F] {s : ℕ}

/-- Each gate checks two input bits and one output bit. The two input positions
can refer to the same wire, and a unary or constant gate can ignore either input. -/
structure CircuitCheck (I : Type*) (s : ℕ) where
  wire : Fin s → Fin 3 → I
  gate : Fin s → Bool → Bool → Bool
  output : I

/-- Correct gate values and an accepting output on a Boolean assignment of all wires. -/
def CircuitCheck.accepts (G : CircuitCheck I s) (z : I → Bool) : Prop :=
  z G.output = true ∧
    ∀ j, z (G.wire j 2) = G.gate j (z (G.wire j 0)) (z (G.wire j 1))

/-- The multilinear interpolation of a gate's truth table, after substituting
the three real wire coordinates. -/
noncomputable def CircuitCheck.gatePoly (G : CircuitCheck I s) (j : Fin s) : MvPolynomial I F :=
  rename (G.wire j) (multilinearExtension fun w =>
    bitVal F (decide (w 2 = G.gate j (w 0) (w 1))))

/-- The verifier's (F_u(z)), for one fixed seed. -/
noncomputable def CircuitCheck.acceptPoly (G : CircuitCheck I s) : MvPolynomial I F :=
  X G.output * ∏ j, G.gatePoly j

theorem CircuitCheck.gatePoly_degree (G : CircuitCheck I s) (j : Fin s) :
    (G.gatePoly j : MvPolynomial I F).totalDegree ≤ 3 := by
  unfold CircuitCheck.gatePoly
  exact (totalDegree_rename_le _ _).trans (by
    simpa only [Fintype.card_fin] using totalDegree_multilinearExtension_le (R := F)
      (fun w : Fin 3 → Bool => bitVal F (decide (w 2 = G.gate j (w 0) (w 1)))))

open scoped Classical in
theorem CircuitCheck.eval_gatePoly (G : CircuitCheck I s) (j : Fin s) (z : I → Bool) :
    eval (bitPoint z) (G.gatePoly j : MvPolynomial I F) =
      if z (G.wire j 2) = G.gate j (z (G.wire j 0)) (z (G.wire j 1)) then 1 else 0 := by
  unfold CircuitCheck.gatePoly
  rw [eval_rename, show ((bitPoint z : I → F) ∘ G.wire j) =
      bitPoint (z ∘ G.wire j) from rfl, eval_multilinearExtension]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem CircuitCheck.acceptPoly_degree (G : CircuitCheck I s) :
    (G.acceptPoly : MvPolynomial I F).totalDegree ≤ 3 * s + 1 := by
  unfold CircuitCheck.acceptPoly
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : ((∏ j, G.gatePoly j) : MvPolynomial I F).totalDegree ≤ s * 3 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin s, (3 : ℕ) := sum_le_sum fun j _ => G.gatePoly_degree (F := F) j
      _ = _ := by simp
  omega

open scoped Classical in
theorem CircuitCheck.eval_acceptPoly (G : CircuitCheck I s) (z : I → Bool) :
    eval (bitPoint z) (G.acceptPoly : MvPolynomial I F) = if G.accepts z then 1 else 0 := by
  classical
  simp only [CircuitCheck.acceptPoly, map_mul, eval_X, map_prod, G.eval_gatePoly]
  by_cases h : G.accepts z
  · rw [ite_eq_left h]
    rw [prod_eq_one (fun j _ => ite_eq_left (h.2 j))]
    simp [bitPoint, h.1]
  · rw [ite_eq_right h]
    cases houtput : z G.output
    · simp [bitPoint, houtput]
    · have hgate : ∃ j, z (G.wire j 2) ≠ G.gate j (z (G.wire j 0)) (z (G.wire j 1)) := by
        by_contra! hn
        exact h ⟨houtput, hn⟩
      obtain ⟨j, hj⟩ := hgate
      rw [prod_eq_zero (mem_univ j) (ite_eq_right hj), mul_zero]

end Papers.LowTotalDegree.Tuple
