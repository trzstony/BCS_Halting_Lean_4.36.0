module

public import Papers.LowTotalDegree.TupleAnswerVerifier
public import Papers.LowTotalDegree.TuplePerfectCompleteness
import Mathlib.Tactic

/-! Construct the accepting field-value, line-coefficient and prediction
readouts from one actual satisfying assignment and its degree-bounded identity
certificate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial EndToEnd StrategyMatrix
open scoped ComplexOrder

variable {F U X Y : Type} [Field F] [DecidableEq F] {h d s : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)
local notation "Poly" => MvPolynomial (Fin h) F

noncomputable def witnessPolynomial (L : FiveLayout (Fin h)) (a : L.Arrays)
    (c : Fin h → Poly) : AnswerIndex h → Poly :=
  Sum.elim (L.encodeArray a) c

noncomputable def witnessBob (L : FiveLayout (Fin h)) (a : L.Arrays)
    (c : Fin h → Poly) (z : Pt) : Sym :=
  fun i => eval z (witnessPolynomial L a c i)

noncomputable def witnessLine (L : FiveLayout (Fin h)) (a : L.Arrays)
    (c : Fin h → Poly) (representative v : Pt) : FiveAnswer F h d :=
  .line (fun i j => (restrictLine (witnessPolynomial L a c i) representative v).coeff j)

noncomputable def witnessPrediction (L : FiveLayout (Fin h)) (a : L.Arrays)
    (i : Fin 5) (y : Fin (L.width i) → F) : FiveAnswer F h d :=
  .predict (eval y (Cslib.BitString.multilinearExtension fun x => Cslib.BitString.bitVal F (a i x)))

omit [DecidableEq F] in
private theorem witnessPolynomial_degree (L : FiveLayout (Fin h)) (a : L.Arrays)
    (c : Fin h → Poly) (hw : ∀ i, L.width i ≤ d) (hc : ∀ j, (c j).totalDegree ≤ d)
    (i : AnswerIndex h) :
    (witnessPolynomial L a c i).totalDegree ≤ d := by
  cases i with
  | inl i => exact (L.encodeArray_degree a i).trans (hw i)
  | inr j => exact hc j

omit [DecidableEq F] in
theorem witness_identityAt (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (a : L.Arrays) (c : Fin h → Poly)
    (hid : L.identityLeft G (L.encodeArray a) = certificateRight c) (z : Pt) :
    identityAt L G z (witnessBob L a c z) :=
  (identityAt_eval_tuple L G (L.encodeArray a) c z).mpr (congrArg (eval z) hid)

theorem witness_line_comparison (L : FiveLayout (Fin h)) (a : L.Arrays) (c : Fin h → Poly)
    (hw : ∀ i, L.width i ≤ d) (hc : ∀ j, (c j).totalDegree ≤ d) (z v : Pt) :
    fiveComparison (d := d) z v 0
      (witnessLine L a c (if hv : v = 0 then 0 else representativeLinear v (firstPivot v hv) z) v)
      (witnessBob L a c z) := by
  classical
  unfold fiveComparison
  by_cases hv : v = 0
  · simp [witnessLine, hv]
  · simp only [dite_eq_right hv, dite_true, witnessLine]
    intro i
    let j := firstPivot v hv
    let a₀ := representativeLinear v j z
    have h := (natDegree_restrictLine_le (witnessPolynomial L a c i) a₀ v).trans
      (witnessPolynomial_degree L a c hw hc i)
    rw [polynomialFromWire_surjective _ h, eval_restrictLine]
    have he := point_from_representative v j z
    have hz : (fun i => a₀ i + (z j / v j) * v i) = z := by
      funext i
      exact congrFun he i
    rw [hz, witnessBob]

theorem witness_prediction_comparison (L : FiveLayout (Fin h)) (a : L.Arrays)
    (c : Fin h → Poly) (z v : Pt) (i : Fin 5) :
    fiveComparison (d := d) z v (predictionTag i) (witnessPrediction L a i (z ∘ L.address i))
      (witnessBob L a c z) := by
  classical
  have hne : predictionTag i ≠ 0 := by
    intro e
    have he := congrArg Fin.val e
    change i.val + 1 = 0 at he
    omega
  have hle : (predictionTag i).val ≤ 5 := by change i.val + 1 ≤ 5; omega
  unfold fiveComparison
  simp only [dite_eq_right hne, dite_eq_left hle, witnessPrediction]
  change eval (z ∘ L.address i) (Cslib.BitString.multilinearExtension _) =
    eval z (L.encodeArray a (⟨i.val + 1 - 1, _⟩ : Fin 5))
  have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin 5) = i := by
    apply Fin.ext
    change i.val + 1 - 1 = i.val
    omega
  rw [hi, FiveLayout.encodeArray, eval_rename]

theorem witness_dummy_comparison (L : FiveLayout (Fin h)) (a : L.Arrays) (c : Fin h → Poly)
    (z v : Pt) (t : Fin 8) (ht : 5 < t.val) :
    fiveComparison (d := d) z v t (.dummy : FiveAnswer F h d) (witnessBob L a c z) := by
  classical
  have h0 : t ≠ 0 := by
    intro e
    rw [e] at ht
    exact (by decide : ¬5 < (0 : Fin 8).val) ht
  simp [fiveComparison, h0, Nat.not_le.mpr ht]

/-- For a satisfiable assignment, the legal wire proof passes every branch
and every point, with the same certificate independent of the checks. -/
theorem verifier_witness (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (a : L.Arrays) (ha : L.satisfies G a) (hwidth : ∀ i, 1 ≤ L.width i)
    (hd : 3 * s + 1 + ∑ i, L.width i ≤ d) :
    ∃ c : Fin h → Poly,
      (∀ i, (c i).totalDegree ≤ d) ∧
      (∀ z : Pt, identityAt L G z (witnessBob L a c z)) ∧
      (∀ z v : Pt, fiveComparison (d := d) z v 0
        (witnessLine L a c (if hv : v = 0 then 0 else representativeLinear v (firstPivot v hv) z) v)
        (witnessBob L a c z)) ∧
      (∀ (z v : Pt) i, fiveComparison (d := d) z v (predictionTag i)
        (witnessPrediction L a i (z ∘ L.address i)) (witnessBob L a c z)) ∧
      (∀ (z v : Pt) (t : Fin 8), 5 < t.val →
        fiveComparison (d := d) z v t (.dummy : FiveAnswer F h d) (witnessBob L a c z)) := by
  obtain ⟨c, hc, hid⟩ := L.acceptance_certificate (F := F) G a ha hwidth hd
  have hw (i : Fin 5) : L.width i ≤ d := by
    have hs : L.width i ≤ ∑ j, L.width j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (L.width j)) (Finset.mem_univ i)
    omega
  exact ⟨c, hc, witness_identityAt L G a c hid, witness_line_comparison L a c hw hc,
    witness_prediction_comparison L a c, witness_dummy_comparison L a c⟩

end Papers.LowTotalDegree.Tuple
