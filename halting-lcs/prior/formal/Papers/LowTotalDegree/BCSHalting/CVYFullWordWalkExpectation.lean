module

public import Papers.LowTotalDegree.BCSHalting.CVYFullWordWalk
public import Papers.LowTotalDegree.BCSHalting.CVYFullWordLocalAverage
public import Papers.LowTotalDegree.BCSHalting.CVYFullLabelEnergy
public import Papers.LowTotalDegree.BCSHalting.CVYFullWalkEffects
public import Papers.LowTotalDegree.BCSHalting.CVYFullWordPairMoment
import Mathlib.Tactic

/-! The uniformly chosen finite ticket history has exactly the matrix
expectation of the prescribed lazy CVY walk. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullWordWalkExpectation

open Matrix Finset Cslib CVYFullWordWalk CVYFullWordLocalAverage CVYFullMatrixMean
open CVYFullMatrixPoincare CVYFullMatrixWalkEnergy CVYFullMatrixWalkAverages
open CVYFullLocalEnergy CVYFullLabelEnergy CVYFullWalkEffects CVYFullWordPairMoment
open scoped BigOperators

variable {n I K S R : Type} [Fintype n] [DecidableEq n] [Fintype K]
local notation "M" => Matrix n n ℂ
local notation "MatEval" => (eval (A := unitary M))

def splitHistory (j : ℕ) : History K (j + 1) ≃ Ticket K × History K j where
  toFun h := (h 0, fun k => h k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv h := Fin.cons_self_tail (α := fun _ => Ticket K) h
  right_inv p := by
    change (Fin.cons (α := fun _ => Ticket K) p.1 p.2 0,
      fun k : Fin j => Fin.cons (α := fun _ => Ticket K) p.1 p.2 k.succ) = p
    simp only [Fin.cons_zero, Fin.cons_succ, Prod.mk.eta]

def meanSample (U : S → unitary M) (G : RotationMap I K) (label : I → S ⊕ R)
    (rels : R → Word S) (j : ℕ) (i : I) : M :=
  mean (fun h : History K j => (MatEval U (sample G label rels j i h) : M))

def ticketValue (U : S → unitary M) (G : RotationMap I K) (label : I → S ⊕ R)
    (rels : R → Word S) (X : I → M) (i : I) (p : Ticket K) : M :=
  if p.1.val < 2 then X i
  else if p.1.val = 2 then X (G.neighbor i p.2.1)
  else
    match label i with
    | .inl s => (orient (U s) p.2.2.1 : M) * X i * (orient (U s) p.2.2.1 : M)ᴴ
    | .inr r =>
      let W := orient (MatEval U (rels r)) p.2.2.1
      optionalLeft W p.2.2.2.1 * X i * optionalRight W p.2.2.2.2

private theorem eval_single {A : Type} [Group A] (U : S → A) (a : Letter S) :
    eval U [a] = signed U a := by simp only [eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]

private theorem eval_oriented (U : S → unitary M) (w : Word S) (b : Bool) :
    MatEval U (oriented w b) = orient (MatEval U w) b := by
  cases b
  · rfl
  · simp only [oriented, orient, ↓reduceIte, eval_inv]

set_option maxHeartbeats 650000 in
-- Expand one ticket, then take the mean over the independent history tail.
theorem mean_tail (U : S → unitary M) (G : RotationMap I K) (label : I → S ⊕ R)
    (rels : R → Word S) (j : ℕ) (i : I) (p : Ticket K) :
    mean (fun h : History K j => (MatEval U (sample G label rels (j + 1) i (Fin.cons p h)) : M)) =
      ticketValue U G label rels (meanSample U G label rels j) i p := by
  by_cases hs : p.1.val < 2
  · simp only [ticketValue, hs, ite_true, sample, Fin.cons_zero, Fin.cons_succ, meanSample]
  · by_cases hm : p.1.val = 2
    · simp only [ticketValue, hm, lt_irrefl, ite_false, ite_true, sample,
        Fin.cons_zero, Fin.cons_succ, meanSample]
    · cases hl : label i with
      | inl s =>
        let a : Letter S := (s, p.2.2.1)
        let V := orient (U s) p.2.2.1
        have he (h : History K j) :
            (MatEval U (sample G label rels (j + 1) i (Fin.cons p h)) : M) =
              (V : M) * (MatEval U (sample G label rels j i h) : M) * (V : M)ᴴ := by
          simp only [sample, Fin.cons_zero, Fin.cons_succ, hs, hm, ite_false, hl]
          change (MatEval U ([a] ++ sample G label rels j i h ++ [flip a]) : M) = _
          rw [eval_append, eval_append, eval_single, eval_single, signed_flip]
          rfl
        simp only [he, ticketValue, hs, hm, ite_false, hl]
        rw [mean_mul_right, mean_mul_left]
        rfl
      | inr r =>
        let w := oriented (rels r) p.2.2.1
        let V := orient (MatEval U (rels r)) p.2.2.1
        have hL (b : Bool) : (MatEval U (if b then w else []) : M) = optionalLeft V b := by
          cases b
          · rfl
          · exact congrArg (fun U₀ : unitary M => (U₀ : M)) (eval_oriented U (rels r) _)
        have hR (b : Bool) : (MatEval U (if b then invWord w else []) : M) = optionalRight V b := by
          cases b
          · rfl
          · change (MatEval U (invWord w) : M) = (V : M)ᴴ
            rw [eval_inv, eval_oriented]
            rfl
        have he (h : History K j) :
            (MatEval U (sample G label rels (j + 1) i (Fin.cons p h)) : M) =
              optionalLeft V p.2.2.2.1 * (MatEval U (sample G label rels j i h) : M) *
                optionalRight V p.2.2.2.2 := by
          simp only [sample, Fin.cons_zero, Fin.cons_succ, hs, hm, ite_false, hl,
            eval_append, Submonoid.coe_mul, hL, hR, w]
        simp only [he, ticketValue, hs, hm, ite_false, hl]
        rw [mean_mul_right, mean_mul_left]
        rfl

variable [Nonempty K]

set_option maxHeartbeats 650000 in
-- The outer four choices give the coefficients 1/2, 1/4, 1/4.
theorem mean_ticket (U : S → unitary M) (G : RotationMap I K) (label : I → S ⊕ R)
    (rels : R → Word S) (X : I → M) (i : I) :
    mean (fun p : Ticket K => ticketValue U G label rels X i p) =
      step G (fun j => labelOperator U (fun r => MatEval U (rels r)) (label j)) X i := by
  rw [mean_prod_fun (fun (b : Fin 4) (p : K × Bool × Bool × Bool) =>
    ticketValue U G label rels X i (b, p))]
  have h (b : Fin 4) :
      mean (fun p : K × Bool × Bool × Bool => ticketValue U G label rels X i (b, p)) =
        if b.val < 2 then X i else if b.val = 2 then walk G X i
          else localMap (labelOperator U (fun r => MatEval U (rels r)) (label i)) (X i) := by
    by_cases hs : b.val < 2
    · simp only [ticketValue, hs, ite_true, mean_const]
    · by_cases hm : b.val = 2
      · simp only [ticketValue, hm, lt_irrefl, ite_false, ite_true]
        rw [mean_prod_fun (fun (k : K) (_ : Bool × Bool × Bool) => X (G.neighbor i k))]
        simp only [mean_const]
        rw [mean_eq_sum, walk_eq_sum]
      · cases hl : label i with
        | inl s =>
          simp only [ticketValue, labelOperator, hs, hm, ite_false, hl, Sum.elim_inl]
          let Y (c : Bool) := (orient (U s) c : M) * X i * (orient (U s) c : M)ᴴ
          change mean (fun p : K × Bool × Bool × Bool => Y p.2.1) = _
          rw [mean_prod_fun (fun (_ : K) (p : Bool × Bool × Bool) => Y p.1)]
          simp only [mean_const]
          rw [mean_prod_fun (fun (c : Bool) (_ : Bool × Bool) => Y c)]
          simp only [mean_const, Y, orient_mean]
        | inr r =>
          simp only [ticketValue, labelOperator, hs, hm, ite_false, hl, Sum.elim_inr]
          let Y (p : Bool × Bool × Bool) :=
            optionalLeft (orient (MatEval U (rels r)) p.1) p.2.1 * X i *
              optionalRight (orient (MatEval U (rels r)) p.1) p.2.2
          change mean (fun p : K × Bool × Bool × Bool => Y p.2) = _
          rw [mean_prod_fun (fun (_ : K) (p : Bool × Bool × Bool) => Y p)]
          simp only [mean_const, Y, relator_insertions_mean]
  simp_rw [h]
  rw [mean_fin_four, step_apply]

theorem meanSample_succ (U : S → unitary M) (G : RotationMap I K) (label : I → S ⊕ R)
    (rels : R → Word S) (j : ℕ) (i : I) :
    meanSample U G label rels (j + 1) i =
      step G (fun t => labelOperator U (fun r => MatEval U (rels r)) (label t))
        (meanSample U G label rels j) i := by
  change mean (fun h : History K (j + 1) => (MatEval U (sample G label rels (j + 1) i h) : M)) = _
  rw [← mean_equiv (splitHistory (K := K) j).symm]
  change mean (fun p : Ticket K × History K j =>
    (MatEval U (sample G label rels (j + 1) i (Fin.cons p.1 p.2)) : M)) = _
  rw [mean_prod_fun (fun (p : Ticket K) (h : History K j) =>
    (MatEval U (sample G label rels (j + 1) i (Fin.cons p h)) : M))]
  simp only [mean_tail, mean_ticket]

theorem meanSample_eq_iterate (U : S → unitary M) (G : RotationMap I K) (label : I → S ⊕ R)
    (rels : R → Word S) (j : ℕ) :
    meanSample U G label rels j =
      iterate G (fun i => labelOperator U (fun r => MatEval U (rels r)) (label i)) j := by
  induction j with
  | zero =>
    funext i
    simp only [meanSample, iterate, sample, eval_empty, Submonoid.coe_one, mean_const]
  | succ j ih =>
    funext i
    rw [meanSample_succ, ih]
    rfl

theorem sample_pair_moment [Nonempty n] (U : S → unitary M) (G : RotationMap I K)
    (label : I → S ⊕ R) (rels : R → Word S) (j : ℕ) (i : I) :
    (𝔼 h : History K j, 𝔼 h' : History K j,
      CVYFullSpectralAmbientSlice.normSq ((MatEval U (samplePair G label rels j i h h') : M) - 1)) =
      2 * (1 - CVYFullSpectralAmbientSlice.normSq
        (iterate G (fun t => labelOperator U (fun r => MatEval U (rels r)) (label t)) j i)) := by
  simp only [samplePair, eval_append, eval_inv, Submonoid.coe_mul]
  rw [← meanSample_eq_iterate U G label rels j]
  exact pair_moment_normalized (fun h : History K j => MatEval U (sample G label rels j i h))

end Papers.LowTotalDegree.BCSHalting.CVYFullWordWalkExpectation
