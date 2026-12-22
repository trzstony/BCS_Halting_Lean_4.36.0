module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyPotential
import Mathlib.Tactic

/-! Actual positive-matrix states and projection increments in the bounded
trajectory for ALT Theorem 4.3. A caller can restrict eligible steps to the
rank-minimal witnesses required in the paper. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyMatrixChain

open Matrix Round ALTNormalizedCoarea ALTLowThreshold ALTGreedyPotential ALTGreedyBudget
open scoped MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k]

local notation "M" => Matrix d d ℂ

abbrev PositiveState (d : Type) [Fintype d] := {S : Matrix d d ℂ // S.PosSemidef}

structure Witness (U : k → unitary M) (κ α : ℝ) (S F P : M) : Prop where
  candidate : IsProj P
  nonzero : P ≠ 0
  improved : IsProj F
  mass : normalizedTrace P / 3 ≤ normalizedTrace F
  overlap : normalizedTrace F / 2 ≤ normalizedTrace (F * lowCut S (κ / 512))
  energy : normalizedEnergy U F ≤ α * normalizedTrace P

def Step (U : k → unitary M) (κ α : ℝ) (eligible : M → M → M → Prop)
    (S T : PositiveState d) : Prop :=
  ∃ F P : M, T.val = S.val + F ∧ Witness U κ α S.val F P ∧ eligible S.val F P

private theorem telescope (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (f (i + 1) - f i)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [Finset.sum_range_succ, hm]
    ring

set_option maxHeartbeats 650000 in
-- The projection-family witnesses are selected through a dependent finite index.
theorem terminal_matrix_chain (U : k → unitary M) (κ α : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hα : 0 ≤ α) (eligible : M → M → M → Prop) (S : PositiveState d) :
    ∃ m ≤ 8 * Fintype.card d, ∃ T : ℕ → PositiveState d, T 0 = S ∧
      ∃ F P : Fin m → M,
        (∀ i, (T (i.val + 1)).val = (T i.val).val + F i ∧
          Witness U κ α (T i.val).val (F i) (P i) ∧ eligible (T i.val).val (F i) (P i)) ∧
        (∑ i, normalizedTrace (P i)) ≤ 8 ∧
        (∑ i, normalizedTrace (F i)) ≤ 8 / 3 ∧
        (∑ i, normalizedEnergy U (F i)) ≤ 8 * α ∧
        (∀ F P : M, Witness U κ α (T m).val F P → ¬ eligible (T m).val F P) := by
  have hinc {X Y : PositiveState d} (h : Step U κ α eligible X Y) :
      potential X.val + 1 / (8 * (Fintype.card d : ℝ)) ≤ potential Y.val := by
    obtain ⟨F, P, hY, hW, _⟩ := h
    rw [hY]
    exact step_fuel X.val F P X.property hW.improved hW.candidate hW.nonzero
      κ hκ hκ' hW.overlap hW.mass
  obtain ⟨m, hm, T, hT, hSteps, hStop⟩ :=
    terminal_chain (Fintype.card d) Fintype.card_pos (Step U κ α eligible)
      (fun X => potential X.val) (fun X => potential_box X.val X.property) hinc S
  have hEach (i : Fin m) : ∃ F P : M, (T (i.val + 1)).val = (T i.val).val + F ∧
      Witness U κ α (T i.val).val F P ∧ eligible (T i.val).val F P := hSteps i.val i.isLt
  choose F P hW using hEach
  have hPoint (i : Fin m) : (3 / 8) * normalizedTrace (F i) ≤
      potential (T (i.val + 1)).val - potential (T i.val).val := by
    rw [(hW i).1]
    exact potential_step (T i.val).val (F i) (T i.val).property (hW i).2.1.improved
      κ hκ hκ' (hW i).2.1.overlap
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin m) _ => hPoint i
  have htel : (∑ i : Fin m, (potential (T (i.val + 1)).val - potential (T i.val).val)) =
      potential (T m).val - potential (T 0).val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => potential (T (i + 1)).val - potential (T i).val)]
    exact telescope (fun t => potential (T t).val) m
  rw [← Finset.mul_sum, htel] at hSum
  have ht' := (potential_box (T m).val (T m).property).2
  have ht₀ := (potential_box (T 0).val (T 0).property).1
  have hF : (∑ i, normalizedTrace (F i)) ≤ 8 / 3 := by linarith only [hSum, ht', ht₀]
  have hMass := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin m) _ => (hW i).2.1.mass
  rw [← Finset.sum_div] at hMass
  have hP : (∑ i, normalizedTrace (P i)) ≤ 8 := by linarith only [hMass, hF]
  have hE := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin m) _ => (hW i).2.1.energy
  rw [← Finset.mul_sum] at hE
  have hEt := hE.trans (mul_le_mul_of_nonneg_left hP hα)
  rw [mul_comm] at hEt
  refine ⟨m, hm, T, hT, F, P, hW, hP, hF, hEt, ?_⟩
  intro F P hW hEl
  exact hStop ⟨(T m).val + F, (T m).property.add hW.improved.posSemidef⟩
    ⟨F, P, rfl, hW, hEl⟩

end Papers.LowTotalDegree.BCSHalting.ALTGreedyMatrixChain
