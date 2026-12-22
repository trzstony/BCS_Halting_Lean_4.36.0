module

public import Papers.LowTotalDegree.DiagonalSampling
public import Papers.LowTotalDegree.OracleCorollaryCompleteness
import Mathlib.Tactic

/-! The Introduction's explicit counterexample for randomly assigned roles.
Both conditional tests pass, while the original point tables disagree at every point. -/

@[expose] public section
namespace Papers.LowTotalDegree.RandomRoles

open Finset Matrix EndToEnd DiagonalSampling OracleCorollary Cslib.Quantum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
local notation "Pt" => (Fin m → F)
local notation "Word" => (Pt → F)
local notation "ρ" => (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)

/-- The shared Boolean is interpreted in the field without assuming characteristic two. -/
def bitValue (b : Bool) : F := if b then 1 else 0

omit [Fintype F] [DecidableEq F] in
theorem bitValue_ne_complement (b : Bool) : bitValue (F := F) b ≠ bitValue (!b) := by
  cases b <;> simp [bitValue]

/-- Alice's original point and line answers for seed b. -/
def alicePoint (b : Bool) : Pt → F := fun _ => bitValue b

/-- Bob's original point answers use the opposite bit. -/
def bobPoint (b : Bool) : Pt → F := alicePoint (!b)

def aliceLine (b : Bool) (_ : Finset Pt) : Word := bobPoint b

def bobLine (b : Bool) (_ : Finset Pt) : Word := alicePoint b

theorem constant_table_in_code (c : F) : (fun _ : Pt => c) ∈ EndToEnd.code F m d := by
  classical
  simp only [EndToEnd.code, mem_filter, mem_univ, true_and]
  exact ⟨MvPolynomial.C c, by simp, fun x => by simp⟩

/-- Both reported line answers are legal, even when the local degree bound is zero. -/
theorem legal_line_answers (b : Bool) (S : Finset Pt) :
    Legal (EndToEnd.code F m d) S (aliceLine b S) ∧ Legal (EndToEnd.code F m d) S (bobLine b S) :=
  ⟨⟨_, constant_table_in_code _, fun _ _ => rfl⟩,
    ⟨_, constant_table_in_code _, fun _ _ => rfl⟩⟩

omit [Fintype F] [DecidableEq F] in
/-- The original point tables disagree on every point, for each fixed shared seed. -/
theorem original_points_disagree (b : Bool) (x : Pt) :
    alicePoint (F := F) b x ≠ bobPoint b x :=
  bitValue_ne_complement b

/-- First orientation: Alice receives a uniform line; Bob receives a point on it. -/
noncomputable def leftLoss (b : Bool) : ℝ :=
  uniformLineAvg fun S x =>
    MixedBlock.prob ρ (deterministic (aliceLine (F := F) (m := m) b S))
      (deterministic (bobPoint b x)) (fun g y => g x ≠ y)

/-- Second orientation: the very same line and point are sent to opposite players. -/
noncomputable def rightLoss (b : Bool) : ℝ :=
  uniformLineAvg fun S x =>
    MixedBlock.prob ρ (deterministic (alicePoint (F := F) (m := m) b x))
      (deterministic (bobLine b S)) (fun y g => y ≠ g x)

/-- Direct comparison of the two original point answers at a common uniform point. -/
noncomputable def originalPointLoss (b : Bool) : ℝ :=
  avg univ fun x =>
    MixedBlock.prob ρ (deterministic (alicePoint (F := F) (m := m) b x))
      (deterministic (bobPoint b x)) (· ≠ ·)

theorem leftLoss_zero (b : Bool) : leftLoss (F := F) (m := m) b = 0 := by
  simp [leftLoss, uniformLineAvg, avg, deterministic_prob, aliceLine]

theorem rightLoss_zero (b : Bool) : rightLoss (F := F) (m := m) b = 0 := by
  simp [rightLoss, uniformLineAvg, avg, deterministic_prob, bobLine]

theorem originalPointLoss_one (b : Bool) : originalPointLoss (F := F) (m := m) b = 1 := by
  unfold originalPointLoss
  calc
    _ = avg univ (fun _ : Pt => 1) := by
      apply congrArg (avg univ)
      funext x
      rw [deterministic_prob, ite_eq_left (original_points_disagree b x)]
      simp
    _ = 1 := avg_const univ_nonempty 1

/-- Both orientations separately pass the randomized-role verifier exactly.
The second conclusion compares the players' unchanged point tables, with
the shared bit uniform and independent of the question and orientation. -/
theorem random_roles (hm : 1 ≤ m) :
    IsPairLaw (lineLaw (F := F) (m := m)) ∧
      (avg univ fun b : Bool => (leftLoss (F := F) (m := m) b +
        rightLoss (F := F) (m := m) b) / 2) = 0 ∧
      (avg univ fun b : Bool => originalPointLoss (F := F) (m := m) b) = 1 := by
  refine ⟨lineLaw_isPairLaw hm, ?_, ?_⟩
  · simp only [leftLoss_zero, rightLoss_zero, add_zero, zero_div]
    exact avg_const univ_nonempty 0
  · simp only [originalPointLoss_one]
    exact avg_const univ_nonempty 1

end Papers.LowTotalDegree.RandomRoles
