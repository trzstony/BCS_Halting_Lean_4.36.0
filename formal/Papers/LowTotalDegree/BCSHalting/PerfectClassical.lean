module

public import CslibFrontier.Computability.Complexity.Problems.XORSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Perfect classical play in the binary linear-system game and the
three-player XOR game. Both use the same executable sparse parity solver. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PerfectClassical

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

/-- Rejection probability on a finite question law. -/
noncomputable def loss {I : Type*} [Fintype I] (p : I → ℝ) (win : I → Prop) : ℝ := by
  classical
  exact ∑ i, if win i then 0 else p i

/-- Zero rejection is precisely pointwise acceptance on its positive support. -/
theorem loss_eq_zero_iff {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (win : I → Prop) : loss p win = 0 ↔ ∀ i, 0 < p i → win i := by
  classical
  refine ⟨fun hz i hi => ?_, fun hw => ?_⟩
  · by_contra hn
    have hle := Finset.single_le_sum
      (s := Finset.univ) (f := fun j => if win j then 0 else p j)
      (fun j _ => by split_ifs <;> simp [hp j]) (Finset.mem_univ i)
    rw [ite_eq_right hn] at hle
    change p i ≤ loss p win at hle
    exact (not_le_of_gt hi) (hz ▸ hle)
  · unfold loss
    apply Finset.sum_eq_zero
    intro i _
    by_cases hpos : 0 < p i
    · simp [hw i hpos]
    · simp [le_antisymm (le_of_not_gt hpos) (hp i)]

/-- A finite-support mixture cannot be perfect unless some deterministic
constituent is perfect. -/
theorem some_zero_loss_of_shared {S : Type*} [Fintype S] (μ : S → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (h1 : ∑ s, μ s = 1)
    (e : S → ℝ) (he : ∀ s, 0 ≤ e s) (hz : ∑ s, μ s * e s = 0) :
    ∃ s, e s = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, 0 < μ s := by
    by_contra! h
    have h0 : ∑ s, μ s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (h s) (hμ s)
    linarith
  refine ⟨s, le_antisymm ?_ (he s)⟩
  have hle := Finset.single_le_sum (s := Finset.univ) (f := fun t => μ t * e t)
    (fun t _ => mul_nonneg (hμ t) (he t)) (Finset.mem_univ s)
  exact nonpos_of_mul_nonpos_right (hz ▸ hle) hs

abbrev LCS := XORSAT.System

/-- An incidence is a row and a displayed variable position. The manuscript's
row sets are represented by lists with distinct entries. -/
abbrev Incidence (F : LCS) := Σ i : Fin F.length, Fin (F.get i).vars.length

/-- Deterministic Alice sends one bit at every listed row position. -/
abbrev RowReplies (F : LCS) := ∀ i : Fin F.length, Fin (F.get i).vars.length → Bool

/-- Check Alice's whole parity and the bit at Bob's queried position. -/
def lcsWin (F : LCS) (a : RowReplies F) (b : ℕ → Bool) (e : Incidence F) : Prop :=
  (List.ofFn (a e.1)).sum = (F.get e.1).rhs ∧ a e.1 e.2 = b ((F.get e.1).vars.get e.2)

/-- Restrict a global assignment to each row. -/
def rowReplies (F : LCS) (b : ℕ → Bool) : RowReplies F :=
  fun i j => b ((F.get i).vars.get j)

/-- Every satisfying assignment gives a perfect strategy with those row
restrictions and its original Bob table. -/
theorem lcsWin_rowReplies (F : LCS) (b : ℕ → Bool) (hb : F.Holds b) (e : Incidence F) :
    lcsWin F (rowReplies F b) b e := by
  refine ⟨?_, rfl⟩
  have h := hb (F.get e.1) (List.get_mem _ _)
  change ((F.get e.1).vars.map b).sum = _ at h
  change (List.ofFn (fun j : Fin _ => b ((F.get e.1).vars.get j))).sum = _
  simpa only [List.get_eq_getElem, List.ofFn_getElem_eq_map] using h

/-- Bob's original deterministic answers satisfy all equations; Alice's
original row replies are already his restrictions. -/
theorem lcsWin_project (F : LCS) (hrow : ∀ i : Fin F.length, 0 < (F.get i).vars.length)
    (a : RowReplies F) (b : ℕ → Bool) (h : ∀ e, lcsWin F a b e) :
    F.Holds b ∧ a = rowReplies F b := by
  have ha : a = rowReplies F b := by
    funext i j
    exact (h ⟨i, j⟩).2
  refine ⟨?_, ha⟩
  subst a
  intro r hr
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
  have hi := (h ⟨i, ⟨0, hrow i⟩⟩).1
  change ((F.get i).vars.map b).sum = _
  change (List.ofFn (fun j : Fin _ => b ((F.get i).vars.get j))).sum = _ at hi
  simpa only [List.get_eq_getElem, List.ofFn_getElem_eq_map] using hi

/-- For a distribution positive on every incidence, perfect classical play
exists if and only if the original system is satisfiable. -/
theorem lcs_perfect_iff (F : LCS) (hrow : ∀ i : Fin F.length, 0 < (F.get i).vars.length)
    (p : Incidence F → ℝ) (hp : ∀ e, 0 < p e) :
    (∃ a : RowReplies F, ∃ b, loss p (lcsWin F a b) = 0) ↔ XORSAT.Satisfiable F := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨b, (lcsWin_project F hrow a b fun e =>
      (loss_eq_zero_iff p (fun e => (hp e).le) _).mp hab e (hp e)).1⟩
  · rintro ⟨b, hb⟩
    exact ⟨rowReplies F b, b, (loss_eq_zero_iff p (fun e => (hp e).le) _).mpr fun e _ =>
      lcsWin_rowReplies F b hb e⟩

/-- The LCS verifier need not read the weights: its perfect cases are decided
by Gaussian elimination in its sparse-system encoding. -/
theorem lcs_solver (F : LCS) (hrow : ∀ i : Fin F.length, 0 < (F.get i).vars.length)
    (p : Incidence F → ℝ) (hp : ∀ e, 0 < p e) :
    XORSAT.solve F = true ↔ ∃ a : RowReplies F, ∃ b, loss p (lcsWin F a b) = 0 :=
  (XORSAT.solve_eq_true_iff F).trans (lcs_perfect_iff F hrow p hp).symm

/-- Native multi-tape polynomial time for the original sparse binary LCS input. -/
theorem lcs_solver_polyTime : ComputableInPolyTime XORSAT.solve XORSAT.encoding encBool :=
  XORSAT.computableInPolyTime_solve

/-- One verifier entry, with separate labels for the original roles. -/
structure XORRow where
  first : ℕ
  second : ℕ
  third : ℕ
  bit : Bool

/-- Explicit binary input encoding for the question triple and parity bit. -/
enc_structure encXORRow : XORRow where
  first : encNat, second : encNat, third : encNat, bit : encBool

/-- One deterministic response table per player. -/
structure XORReplies where
  first : ℕ → Bool
  second : ℕ → Bool
  third : ℕ → Bool

/-- Addition of bits is XOR, so this is precisely the three-answer parity test. -/
def xorWin (r : XORRow) (s : XORReplies) : Prop :=
  s.first r.first + s.second r.second + s.third r.third = r.bit

/-- Project the global assignment onto the three disjoint variable sets. -/
def xorProject (z : ℕ → Bool) : XORReplies :=
  ⟨fun x => z (3 * x), fun y => z (3 * y + 1), fun w => z (3 * w + 2)⟩

/-- Merge role tables back into a single assignment by the tag modulo three. -/
def xorMerge (s : XORReplies) (j : ℕ) : Bool :=
  if j % 3 = 0 then s.first (j / 3)
  else if j % 3 = 1 then s.second (j / 3)
  else s.third (j / 3)

/-- Projection recovers all three original response tables. -/
theorem xorProject_merge (s : XORReplies) : xorProject (xorMerge s) = s := by
  cases s with
  | mk a b c =>
    have h (x k : ℕ) (hk : k < 3) : (3 * x + k) % 3 = k ∧ (3 * x + k) / 3 = x := by omega
    have ha : (fun x => xorMerge ⟨a, b, c⟩ (3 * x)) = a := by
      funext x
      simp [xorMerge, show (3 * x) % 3 = 0 by omega, show (3 * x) / 3 = x by omega]
    have hb : (fun x => xorMerge ⟨a, b, c⟩ (3 * x + 1)) = b := by
      funext x
      have hx := h x 1 (by decide)
      simp [xorMerge, hx.1, hx.2]
    have hc : (fun x => xorMerge ⟨a, b, c⟩ (3 * x + 2)) = c := by
      funext x
      have hx := h x 2 (by decide)
      simp [xorMerge, hx.1, hx.2]
    simp [xorProject, ha, hb, hc]

/-- Compile one XOR check to exactly one ordinary binary affine equation. -/
def xorEquation (r : XORRow) : AffineEquation ℕ :=
  ⟨[3 * r.first, 3 * r.second + 1, 3 * r.third + 2], r.bit⟩

/-- No equation is reordered, duplicated, or cancelled by this compiler. -/
def xorSystem (F : List XORRow) : XORSAT.System := F.map xorEquation

/-- Exact parity evaluation on the role projection. -/
theorem xorEquation_holds (r : XORRow) (z : ℕ → Bool) :
    (xorEquation r).Holds z ↔ xorWin r (xorProject z) := by
  change (List.map z (xorEquation r).vars).sum = _ ↔ _
  simp [xorEquation, xorWin, xorProject, add_assoc]

/-- Exact assignment-wise equivalence in both directions. -/
theorem xorSystem_holds (F : List XORRow) (z : ℕ → Bool) :
    (xorSystem F).Holds z ↔ ∀ r ∈ F, xorWin r (xorProject z) := by
  refine ⟨fun h r hr => (xorEquation_holds r z).mp (h _ (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
  intro h r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact (xorEquation_holds q z).mpr (h q hq)

/-- An XOR game has a perfect classical strategy precisely when its binary
system is satisfiable. The input here is the list of positive-weight entries. -/
theorem xor_perfect_iff (F : List XORRow) (p : Fin F.length → ℝ) (hp : ∀ i, 0 < p i) :
    (∃ s, loss p (fun i => xorWin (F.get i) s) = 0) ↔ XORSAT.Satisfiable (xorSystem F) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    refine ⟨xorMerge s, (xorSystem_holds F _).mpr ?_⟩
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    rw [xorProject_merge]
    exact (loss_eq_zero_iff p (fun j => (hp j).le) _).mp hs i (hp i)
  · rintro ⟨z, hz⟩
    refine ⟨xorProject z, (loss_eq_zero_iff p (fun j => (hp j).le) _).mpr ?_⟩
    exact fun i _ => (xorSystem_holds F z).mp hz _ (List.get_mem _ _)

/-- Executable perfect-classical XOR decision on its positive support. -/
def xorSolve (F : List XORRow) : Bool := XORSAT.solve (xorSystem F)

/-- The executable decision checks exactly perfect-classical play. -/
theorem xor_solver (F : List XORRow) (p : Fin F.length → ℝ) (hp : ∀ i, 0 < p i) :
    xorSolve F = true ↔ ∃ s, loss p (fun i => xorWin (F.get i) s) = 0 :=
  (XORSAT.solve_eq_true_iff _).trans (xor_perfect_iff F p hp).symm

/-- Tagging binary labels and emitting the resulting equations is a native
polynomial-time compiler. -/
theorem xorSystem_polyTime :
    ComputableInPolyTime xorSystem (encList encXORRow) XORSAT.encoding := by
  unfold xorSystem XORSAT.encoding xorEquation
  fun_prop

/-- The XOR-game decision including its compiler has a native multi-tape
polynomial-time bound. -/
theorem xor_solver_polyTime : ComputableInPolyTime xorSolve (encList encXORRow) encBool :=
  XORSAT.computableInPolyTime_solve.comp xorSystem_polyTime


/-- Every rejection probability is nonnegative. -/
theorem loss_nonneg {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (win : I → Prop) : 0 ≤ loss p win := by
  unfold loss
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> simp [hp i]

/-- Winning probability of the best deterministic strategy on a finite law. -/
noncomputable def classicalValue {I S : Type*} [Fintype I] (p : I → ℝ)
    (win : S → I → Prop) : ℝ := sSup (Set.range fun s => 1 - loss p (win s))

/-- The best classical probability is attained: even if the displayed strategy
type has unused infinite tables, there are only finitely many outcome patterns. -/
theorem classicalValue_attained {I S : Type*} [Fintype I] [Nonempty S] (p : I → ℝ)
    (win : S → I → Prop) : ∃ s, classicalValue p win = 1 - loss p (win s) := by
  classical
  let f : (I → Bool) → ℝ := fun w => 1 - loss p fun i => w i = true
  have hsub : Set.range (fun s => 1 - loss p (win s)) ⊆ Set.range f := by
    rintro _ ⟨s, rfl⟩
    refine ⟨fun i => decide (win s i), ?_⟩
    simp only [f, decide_eq_true_eq]
  have hfinite := (Set.finite_range f).subset hsub
  obtain ⟨v, hv⟩ := hfinite.isCompact.exists_isGreatest (Set.range_nonempty _)
  obtain ⟨s, rfl⟩ := hv.1
  exact ⟨s, hv.csSup_eq⟩

/-- Finite classical value one and an actual perfect strategy are equivalent. -/
theorem classicalValue_eq_one_iff {I S : Type*} [Fintype I] [Nonempty S] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (win : S → I → Prop) :
    classicalValue p win = 1 ↔ ∃ s, loss p (win s) = 0 := by
  refine ⟨fun h => ?_, fun ⟨s, hs⟩ => ?_⟩
  · obtain ⟨s, hv⟩ := classicalValue_attained p win
    exact ⟨s, by linarith⟩
  · have hu : BddAbove (Set.range fun t => 1 - loss p (win t)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      linarith [loss_nonneg p hp (win t)]
    have hle := le_csSup hu (Set.mem_range_self s)
    obtain ⟨t, ht⟩ := classicalValue_attained p win
    change 1 - loss p (win s) ≤ classicalValue p win at hle
    linarith [loss_nonneg p hp (win t)]

end Papers.LowTotalDegree.BCSHalting.PerfectClassical
