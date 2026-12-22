module

public import Papers.LowTotalDegree.ProjectionPCPDyadicGame
import Mathlib.Tactic

/-! Executable fair-bit sampling of a dyadic table: read the bit word as a
uniform index and scan the weighted rows by subtracting skipped counts.
The comparison counter records the exact length of the traversed prefix. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPDyadicSampler

open Finset
open scoped BigOperators

def total {E : Type} (rows : List (E × ℕ)) : ℕ :=
  (rows.map Prod.snd).sum

@[simp] theorem total_nil {E : Type} : total ([] : List (E × ℕ)) = 0 := rfl

@[simp] theorem total_cons {E : Type} (x : E × ℕ) (xs : List (E × ℕ)) :
    total (x :: xs) = x.2 + total xs := rfl

/-- The first component is the sampled row label; the second is the number
of row-width tests actually evaluated. -/
def drawCounted {E : Type} :
    (rows : List (E × ℕ)) → Fin (total rows) → E × ℕ
  | [], i => i.elim0
  | (x,n) :: xs, i =>
      if h : i.val < n then (x, 1) else
        let r := drawCounted xs ⟨i.val - n, by
          have hi := i.isLt
          simp only [total_cons] at hi
          omega⟩
        (r.1, r.2 + 1)

def draw {E : Type} (rows : List (E × ℕ)) (i : Fin (total rows)) : E :=
  (drawCounted rows i).1

theorem comparisons_le {E : Type} (rows : List (E × ℕ)) (i : Fin (total rows)) :
    (drawCounted rows i).2 ≤ rows.length := by
  induction rows with
  | nil => exact i.elim0
  | cons x xs ih =>
    obtain ⟨a, n⟩ := x
    rw [drawCounted]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem rowCount_le {E : Type} (rows : List (E × ℕ)) (x : E × ℕ) (hx : x ∈ rows) :
    x.2 ≤ total rows :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem operands_bound {E : Type} {b : ℕ} (rows : List (E × ℕ))
    (ht : total rows ≤ 2 ^ b) (i : Fin (total rows)) :
    i.val < 2 ^ b ∧ ∀ x ∈ rows, x.2 < 2 ^ (b + 1) := by
  refine ⟨i.isLt.trans_le ht, fun x hx => ?_⟩
  have h := (rowCount_le rows x hx).trans ht
  rw [pow_succ]
  have hPow : 0 < (2 : ℕ) ^ b := by positivity
  omega

/-- Iterated halving, ordered by the first bit. Both directions are
computable and use no enumeration of the exponentially many bit words. -/
def fairIndex : (b : ℕ) → (Fin b → Bool) ≃ Fin (2 ^ b)
  | 0 => (Equiv.ofUnique _ (Fin 1)).trans (finCongr (by simp))
  | b + 1 =>
      (Fin.consEquiv (fun _ : Fin (b + 1) => Bool)).symm.trans <|
        (Equiv.prodCongr (Equiv.refl Bool) (fairIndex b)).trans <|
          (Equiv.boolProdEquivSum _).trans <|
            finSumFinEquiv.trans (finCongr (by rw [pow_succ]; omega))

theorem draw_sum {E : Type} (rows : List (E × ℕ)) (f : E → ℝ) :
    (∑ i : Fin (total rows), f (draw rows i)) =
      ((rows.map fun z => (z.2 : ℝ) * f z.1).sum) := by
  induction rows with
  | nil =>
    change (∑ i : Fin 0, f (draw [] i)) = 0
    simp
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    change (∑ i : Fin (n + total xs), f (draw ((a,n) :: xs) i)) = _
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin n ⊕ Fin (total xs) ≃ Fin (n + total xs)),
      Fintype.sum_sum_type]
    have hl (i : Fin n) : draw ((a,n) :: xs) (Fin.castAdd (total xs) i) = a := by
      simp only [draw, drawCounted, Fin.val_castAdd, dite_eq_left i.isLt]
    have hr (i : Fin (total xs)) : draw ((a,n) :: xs) (Fin.natAdd n i) = draw xs i := by
      have h : ¬ (Fin.natAdd n i).val < n := by simp
      simp only [draw, drawCounted]
      split
      · rename_i hp
        exact False.elim (h hp)
      · apply congrArg (fun j => (drawCounted xs j).1)
        apply Fin.ext
        change n + i.val - n = i.val
        omega
    have hRight :
        (∑ i : Fin (total xs), f (draw ((a,n) :: xs) (Fin.natAdd n i))) =
          ∑ i : Fin (total xs), f (draw xs i) :=
      sum_congr rfl (fun i _ => congrArg f (hr i))
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hl,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, List.map_cons, List.sum_cons]
    exact congrArg (fun z : ℝ => (n : ℝ) * f a + z) (hRight.trans ih)

/-- An exact finite uniform-bit sampler with a linear number of integer
comparisons in the number of listed rows. -/
def sample {E : Type} {b : ℕ} (rows : List (E × ℕ)) (h : total rows = 2 ^ b)
    (bits : Fin b → Bool) : E :=
  draw rows (Fin.cast h.symm (fairIndex b bits))

theorem sample_law {E : Type} {b : ℕ} (rows : List (E × ℕ)) (h : total rows = 2 ^ b) (f : E → ℝ) :
    (𝔼 t : Fin b → Bool, f (sample rows h t)) =
      ((rows.map fun z => (z.2 : ℝ) * f z.1).sum) / ((2 ^ b : ℕ) : ℝ) := by
  let e := (fairIndex b).trans (finCongr h.symm)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  change (∑ t, f (draw rows (e t))) / _ = _
  rw [Equiv.sum_comp e (fun i => f (draw rows i)), draw_sum]

end Papers.LowTotalDegree.ProjectionPCPDyadicSampler
