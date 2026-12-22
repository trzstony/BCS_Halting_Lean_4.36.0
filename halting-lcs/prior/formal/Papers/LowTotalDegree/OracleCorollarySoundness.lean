module

public import Papers.LowTotalDegree.OracleCorollaryLineBridge
public import Papers.LowTotalDegree.OracleCorollaryReplay
import Mathlib.Tactic

/-! Measure the decoded table before interacting with Alice. Conditional
transcript probabilities have a classical visible-history replay, so the
original verifier's soundness applies separately to each retained table. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum RevisedTensor
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J C X A Msg R : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype X] [Fintype A] [Fintype R]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq A]

local notation "D" => Matrix (I × J) (I × J) ℂ

/-- Classical rejection for table q and an unbounded classical response
policy. The policy sees visible history, not the verifier's private coin. -/
noncomputable def classicalReject {n : ℕ} (w : C → ℝ) (x : C → X)
    (next : C → History Msg R → Msg) (reject : C → (Fin n → R) → A → Bool)
    (q : X → A) (policy : History Msg R → Msg → R → ℝ) : ℝ :=
  ∑ c, w c * ∑ t : Fin n → R, if reject c t (q (x c)) = true then
    replay next policy c (List.ofFn t) else 0

/-- The original classical no-case hypothesis, quantified over fixed legal
tables and normalized, nonnegative visible-history policy kernels. -/
def FixedTableSoundness {n : ℕ} (w : C → ℝ) (x : C → X)
    (next : C → History Msg R → Msg) (reject : C → (Fin n → R) → A → Bool)
    (legal : Finset (X → A)) (α : ℝ) : Prop :=
  ∀ q ∈ legal, ∀ policy : History Msg R → Msg → R → ℝ,
    (∀ h m a, 0 ≤ policy h m a) → (∀ h m, ∑ a, policy h m a = 1) →
    α ≤ classicalReject w x next reject q policy

/-- The post-replacement strategy is rejected with probability at least α.
The proof conditions on an outcome of Bob's fixed full-table measurement
and uses the conditional replay, including unreachable histories. -/
theorem decoded_table_rejection_ge {n : ℕ} {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (w : C → ℝ) (x : C → X) (next : C → History Msg R → Msg)
    (M : C → POVM (Fin n → R) I) (E : PrefixEffects Msg R I) (fallback : R)
    (hM : ∀ c t, (M c).effect t = E.effect (view next c (List.ofFn t)))
    (reject : C → (Fin n → R) → A → Bool) (Q : POVM (X → A) J)
    (legal : Finset (X → A)) (hQ : ∀ q ∉ legal, Q.effect q = 0) (α : ℝ)
    (sound : FixedTableSoundness w x next reject legal α) :
    α ≤ rejection ρ w x (fun c => rejectionEffect (M c) (reject c))
      (fun z => (evaluated Q z).effect) := by
  classical
  let mass (q : X → A) := born ρ 1 (Q.effect q)
  let bad (q : X → A) :=
    ∑ c, w c * ∑ t : Fin n → R, if reject c t (q (x c)) = true then
      born ρ ((M c).effect t) (Q.effect q) else 0
  have hsum : (∑ q, mass q) = 1 := by
    unfold mass
    rw [← born_sum_right univ, Q.sum_effect]
    simp only [born, Matrix.one_kronecker_one, one_mul, hρ1, Complex.one_re]
  have hbad : rejection ρ w x (fun c => rejectionEffect (M c) (reject c))
      (fun z => (evaluated Q z).effect) = ∑ q, bad q := by
    rw [rejection_eq_transcript]
    simp only [evaluated, mixed_prob_map_right hρ]
    simp only [MixedBlock.prob, bad, Finset.mul_sum]
    calc
      _ = ∑ c, ∑ q, ∑ t, w c * if reject c t (q (x c)) = true then
          born ρ ((M c).effect t) (Q.effect q) else 0 := by
        refine sum_congr rfl fun c _ => ?_
        unfold born
        rw [Finset.sum_comm]
        refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => ?_
        by_cases h : reject c t (q (x c)) = true <;> simp [h]
      _ = _ := sum_comm
  rw [hbad, ← mul_one α, ← hsum, mul_sum]
  refine sum_le_sum fun q _ => ?_
  have hmass0 : 0 ≤ mass q := born_nonneg hρ zero_le_one (Q.posSemidef q).nonneg
  by_cases hm : mass q = 0
  · have hz c t : born ρ ((M c).effect t) (Q.effect q) = 0 := by
      apply le_antisymm _ (born_nonneg hρ ((M c).posSemidef t).nonneg (Q.posSemidef q).nonneg)
      rw [← hm]
      exact born_mono hρ ((M c).posSemidef t).nonneg (Q.posSemidef q).nonneg
        (povm_effect_le_one (M c) t) le_rfl
    simp [hm, bad, hz]
  · have hp : 0 < mass q := lt_of_le_of_ne hmass0 (fun he => hm he.symm)
    have hlegal : q ∈ legal := by
      by_contra hnot
      have hz := hQ q hnot
      apply hm
      simp [mass, hz, born]
    let policy := conditionalReply ρ E (Q.effect q) fallback
    have hb : mass q * classicalReject w x next reject q policy = bad q := by
      unfold classicalReject bad
      simp only [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      refine sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · unfold policy
        rw [replay_eq_conditional_born hρ E (Q.posSemidef q).nonneg hp fallback]
        rw [← hM]
        change mass q * (w c * (born ρ ((M c).effect t) (Q.effect q) / mass q)) = _
        field_simp [hm]
      · simp only [mul_zero]
    calc
      α * mass q = mass q * α := mul_comm _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left (sound q hlegal policy
        (conditionalReply_nonneg hρ E (Q.posSemidef q).nonneg fallback)
        (conditionalReply_normalized ρ E (Q.effect q) fallback)) hmass0).trans_eq hb

end Papers.LowTotalDegree.OracleCorollary
