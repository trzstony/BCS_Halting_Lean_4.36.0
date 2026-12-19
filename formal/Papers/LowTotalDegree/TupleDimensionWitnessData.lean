module

public import Papers.LowTotalDegree.TupleIndividualCode
import Mathlib.Tactic

/-! The explicit single-component witness to the dimension loss in the
simultaneous individual-degree test. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple.DimensionWitness

open Finset DiagonalSampling Matrix MvPolynomial Cslib.Quantum EndToEnd StrategyMatrix
open scoped ComplexOrder Kronecker

variable {F A B : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {m d : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (Unit → F)
local notation "Axis" => (Unit → Fin (d + 1) → F)
local notation "Diag" => (Unit → Fin ((m + 1) * d + 1) → F)
local notation "Density" => Matrix (Unit × Unit) (Unit × Unit) ℂ

/-- A deterministic answer is projective on the one-dimensional local space. -/
def deterministic (a : A) : POVM A Unit where
  effect b := if b = a then 1 else 0
  posSemidef b := by
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  sum_effect := by simp

theorem deterministic_proj (a : A) : IsProjPOVM (deterministic a) := by
  intro b
  simp only [deterministic]
  split_ifs <;> simp

/-- The one-dimensional density is normalized. -/
theorem state_trace : (1 : Density).trace = 1 := by simp [Matrix.trace]

open scoped Classical in
theorem prob_deterministic (a : A) (b : B) (p : A → B → Prop) :
    MixedBlock.prob (1 : Density) (deterministic a) (deterministic b) p =
      if p a b then 1 else 0 := by
  classical
  unfold MixedBlock.prob
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp [deterministic]
    · intro j _ hj
      simp [deterministic, hj]
    · simp
  · intro i _ hi
    simp [deterministic, hi]
  · simp

omit [Fintype F] [DecidableEq F] in
def pointValue (d : ℕ) (x : Pt) : Sym := fun _ => x 0 ^ (d + 1)

omit [Fintype F] [DecidableEq F] in
noncomputable def monomial (m d : ℕ) : MvPolynomial (Fin (m + 1)) F := X 0 ^ (d + 1)

omit [Fintype F] [DecidableEq F] in
theorem monomial_degree (m d : ℕ) : (monomial (F := F) m d).totalDegree ≤ d + 1 :=
  totalDegree_pow _ _ |>.trans (by simp)

/-- Axis answers only see the other coordinates. On the first axis this
prescribes the zero polynomial; on every other axis it is the true constant. -/
noncomputable def axisReply (j : Fin (m + 1)) (y : Fin m → F) : Axis :=
  let a := Sum.elim (fun _ : Fin 1 => (0 : F)) y ((axisSplitEquiv j).symm 0)
  fun _ i => (Polynomial.C (a ^ (d + 1))).coeff i

omit [Fintype F] [DecidableEq F] in
theorem other_coordinate (j : Fin (m + 1)) (hj : j ≠ 0) (x : Pt) :
    Sum.elim (fun _ : Fin 1 => (0 : F)) (x ∘ axisSplitEquiv j ∘ Sum.inr)
      ((axisSplitEquiv j).symm 0) = x 0 := by
  have h := (axisSplitEquiv j).apply_symm_apply (0 : Fin (m + 1))
  cases e : (axisSplitEquiv j).symm 0 with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    rw [e, hi, axisSplitEquiv_hidden] at h
    exact (hj h).elim
  | inr k =>
    rw [e] at h
    exact congrArg x h

omit [Fintype F] [DecidableEq F] in
theorem first_coordinate (x : Pt) :
    Sum.elim (fun _ : Fin 1 => (0 : F)) (x ∘ axisSplitEquiv 0 ∘ Sum.inr)
      ((axisSplitEquiv (0 : Fin (m + 1))).symm 0) = 0 := by
  have h := (axisSplitEquiv (0 : Fin (m + 1))).symm_apply_apply (Sum.inl (0 : Fin 1))
  rw [axisSplitEquiv_hidden] at h
  rw [h]
  rfl

/-- The exact true restriction of the test table to the canonical diagonal. -/
noncomputable def diagonalReply (j : Fin (m + 1)) (raw b : Pt) : Diag :=
  fun _ i => (restrictLine (monomial m d) b (suffixDirection j raw)).coeff i

omit [Fintype F] [DecidableEq F] in
theorem eval_axisReply_eq (j : Fin (m + 1)) (x : Pt) :
    (fun i => eval (x ∘ axisSplitEquiv j ∘ Sum.inl)
        (axisPolynomial (axisReply (d := d) j (x ∘ axisSplitEquiv j ∘ Sum.inr) i))) =
      if j = 0 then (0 : Sym) else pointValue d x := by
  funext i
  unfold axisReply
  rw [axisPolynomial_eval, polynomialFromWire_surjective _ (by simp), Polynomial.eval_C]
  by_cases h : j = 0
  · subst j
    simp only [first_coordinate, zero_pow (Nat.succ_ne_zero d), ite_true, Pi.zero_apply]
  · rw [other_coordinate j h, ite_eq_right h]
    rfl

omit [Fintype F] in
theorem eval_diagonalReply_eq (hD : d + 1 ≤ (m + 1) * d) (j : Fin (m + 1)) (x raw : Pt) :
    individualDiagonalWord (suffixDirection j raw)
      (diagonalReply (d := d) j raw (individualDiagRepresentative j x raw)) x = pointValue d x := by
  let v := suffixDirection j raw
  have hdeg (b : Pt) :
      (restrictLine (monomial m d) b v).natDegree ≤ (m + 1) * d :=
    (natDegree_restrictLine_le _ _ _).trans ((monomial_degree m d).trans hD)
  funext i
  by_cases hv : v = 0
  · change suffixDirection j raw = 0 at hv
    simp only [individualDiagonalWord, individualDiagRepresentative, hv, dite_true]
    unfold diagonalReply
    rw [polynomialFromWire_surjective _ (hdeg x), eval_restrictLine]
    simp [monomial, pointValue]
  · change suffixDirection j raw ≠ 0 at hv
    simp only [individualDiagonalWord, individualDiagRepresentative, hv, dite_false]
    unfold diagonalReply
    rw [polynomialFromWire_surjective _ (hdeg _), eval_restrictLine]
    have he := point_from_representative v (firstPivot v hv) x
    change eval (fun i => representativeLinear v (firstPivot v hv) x i +
      x (firstPivot v hv) / v (firstPivot v hv) * v i) (monomial m d) = _
    rw [show (fun i => representativeLinear v (firstPivot v hv) x i +
      x (firstPivot v hv) / v (firstPivot v hv) * v i) = x from funext (congrFun he)]
    simp [monomial, pointValue]

/-- Both provers send these replies without shared randomness or entanglement. -/
noncomputable def player (L : Type) (m d : ℕ) : IndividualVerifierPlayer F Unit L Unit m d where
  point x := deterministic (pointValue d x)
  axis _ j y := deterministic (axisReply j y)
  diagonal _ j raw b := deterministic (diagonalReply j raw b)

end Papers.LowTotalDegree.Tuple.DimensionWitness
