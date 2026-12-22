module

public import Papers.LowTotalDegree.TupleConditionalProgram
import Mathlib.Tactic

/-! A concrete dense-matrix representation for source sampler stages, with
a checked arithmetic charge per realized branch. The routines that supply
each matrix from earlier readouts are inputs to this model. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset

/-- A dense readout, with all input and output coordinates explicit. -/
def denseStageRead {A O : Type} [Fintype A] (M : O → A → ZMod 2) :
    BinaryWord A →ₗ[ZMod 2] BinaryWord O where
  toFun u o := ∑ a, u a * M o a
  map_add' u v := by funext o; simp [add_mul, sum_add_distrib]
  map_smul' c u := by
    funext o
    simp [smul_eq_mul, mul_assoc, mul_sum]

theorem denseStageRead_apply {A O : Type} [Fintype A] (M : O → A → ZMod 2)
    (u : BinaryWord A) (o : O) : denseStageRead M u o = ∑ a, u a * M o a := rfl

/-- Every linear stage is represented by its values on single-bit inputs.
This equality does not assume a fast oracle for constructing the matrix. -/
theorem denseStageRead_of_basis {A O : Type} [Fintype A] [DecidableEq A]
    (read : BinaryWord A →ₗ[ZMod 2] BinaryWord O) :
    denseStageRead (fun o a => read (Pi.single a 1) o) = read := by
  apply LinearMap.ext
  intro u
  funext o
  change (∑ a, u a * read (Pi.single a 1) o) = read u o
  have h (a : A) : u a • (Pi.single a (1 : ZMod 2) : BinaryWord A) = Pi.single a (u a) := by
    funext i
    by_cases he : i = a <;> simp [he, Pi.single_eq_of_ne]
  conv_rhs =>
    rw [← Finset.univ_sum_single u, map_sum]
  rw [Finset.sum_apply]
  apply sum_congr rfl
  intro a _
  rw [← h, map_smul]
  rfl

/-- Branches explicitly return the dense matrix dimensions. Source programs
may choose arbitrary fresh blocks and readout matrices from prior outputs. -/
inductive DenseSampler (S X : Type) : ℕ → Type 1 where
  | done (x : X) : DenseSampler S X 0
  | step {k : ℕ} (B : Finset S) (out : ℕ) (M : Fin out → B → ZMod 2)
      (next : BinaryWord (Fin out) → DenseSampler S X k) : DenseSampler S X (k + 1)

namespace DenseSampler

variable {S X : Type} {k : ℕ}

def toProgram : {k : ℕ} → DenseSampler S X k → ConditionalProgram S X k
  | 0, .done x => .done x
  | _ + 1, .step B out M next =>
    .step B (Fin out) inferInstance (denseStageRead M) (fun o => (next o).toProgram)

/-- Return the terminal question, fresh input bits consumed, and charged
coefficient operations. Each entry in the materialized dense matrix uses one
multiply and one addition in this conservative arithmetic model. -/
def runCharged : {k : ℕ} → DenseSampler S X k → BinaryWord S → X × ℕ × ℕ
  | 0, .done x, _ => (x, 0, 0)
  | _ + 1, .step B out M next, u =>
    let r := (next (denseStageRead M (fun b : B => u b.val))).runCharged u
    (r.1, r.2.1 + B.card, r.2.2 + 2 * out * B.card)

theorem runCharged_question (p : DenseSampler S X k) (u : BinaryWord S) :
    (p.runCharged u).1 = p.toProgram.run u := by
  induction p with
  | done x => rfl
  | step B out M next ih => exact ih _

/-- A public cap on the number of output bits per stage on every branch. -/
def OutputBound (W : ℕ) : {k : ℕ} → DenseSampler S X k → Prop
  | 0, .done _ => True
  | _ + 1, .step _ out _ next => out ≤ W ∧ ∀ o, OutputBound W (next o)

theorem runCharged_bitCount [DecidableEq S] (p : DenseSampler S X k)
    (rem : Finset S) (hp : p.toProgram.Consumes rem) (u : BinaryWord S) :
    (p.runCharged u).2.1 = rem.card := by
  induction p generalizing rem with
  | done x =>
    change rem = ∅ at hp
    simp [hp, runCharged]
  | step B out M next ih =>
    have hB := hp.1
    let o := denseStageRead M (fun b : B => u b.val)
    change ((next o).runCharged u).2.1 + B.card = rem.card
    rw [ih o _ (hp.2 o), card_sdiff_of_subset hB, Nat.sub_add_cancel (card_le_card hB)]

theorem runCharged_coeffCost (p : DenseSampler S X k) (W : ℕ) (hW : p.OutputBound W)
    (u : BinaryWord S) :
    (p.runCharged u).2.2 ≤ 2 * W * (p.runCharged u).2.1 := by
  induction p with
  | done x => simp [runCharged]
  | step B out M next ih =>
    let o := denseStageRead M (fun b : B => u b.val)
    change ((next o).runCharged u).2.2 + 2 * out * B.card ≤
      2 * W * (((next o).runCharged u).2.1 + B.card)
    rw [mul_add]
    exact Nat.add_le_add (ih o (hW.2 o)) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hW.1))

/-- Under the manuscript's exact partition invariant, all dense linear
arithmetic along the branch uses at most twice the seed length times the
maximum stage output width. Conditional matrix construction is not charged. -/
theorem runCharged_seedBound [Fintype S] [DecidableEq S] (p : DenseSampler S X k)
    (hp : p.toProgram.Consumes univ) (W : ℕ) (hW : p.OutputBound W) (u : BinaryWord S) :
    (p.runCharged u).2.1 = Fintype.card S ∧ (p.runCharged u).2.2 ≤ 2 * W * Fintype.card S := by
  have hb := runCharged_bitCount p univ hp u
  rw [card_univ] at hb
  exact ⟨hb, (runCharged_coeffCost p W hW u).trans_eq (congrArg (2 * W * ·) hb)⟩

end DenseSampler

end Papers.LowTotalDegree.Tuple
