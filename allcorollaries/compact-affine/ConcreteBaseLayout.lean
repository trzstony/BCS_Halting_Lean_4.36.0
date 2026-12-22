import ExplicitCompiler
import SortedBaseRows
import CompactAffineTransport
import Mathlib.Tactic

/-! The abstract compact affine game on the actual array of width-three
row occurrences, after sorting variable names within each row. -/

namespace HaltingLCS.ConcreteBaseLayout

open ExplicitCompiler SortedBaseRows CompactAffineTransport
open Papers.LowTotalDegree.BCSHalting

def Fits (rows : Array BaseRow) (B : ℕ) : Prop :=
  ∀ x : Fin rows.size,
    let r := rows.getD x.val default
    r.a < B ∧ r.b < B ∧ r.c < B

def Sorted (rows : Array BaseRow) : Prop :=
  ∀ x : Fin rows.size,
    let r := rows.getD x.val default
    r.a < r.b ∧ r.b < r.c

def varAt (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B)
    (x : Fin rows.size) (j : Fin 3) : Fin B := by
  refine ⟨boardVar (rows.getD x.val default) j.val, ?_⟩
  have hh := hfit x
  simp at hh
  fin_cases j <;> simp [boardVar, hh.1, hh.2.1, hh.2.2]

theorem varAt_strictMono (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B)
    (hsort : Sorted rows) (x : Fin rows.size) : StrictMono (varAt rows B hfit x) := by
  have hh := hsort x
  simp at hh
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [varAt, boardVar, Fin.lt_def] at hij ⊢ <;> omega

def rowEmbedding (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B)
    (hsort : Sorted rows) (x : Fin rows.size) : Fin 3 ↪ Fin B :=
  ⟨varAt rows B hfit x, (varAt_strictMono rows B hfit hsort x).injective⟩

def layout (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B) (hsort : Sorted rows) :
    BaseGame.Layout (Fin rows.size) (Fin B) where
  support x := Finset.univ.map (rowEmbedding rows B hfit hsort x)
  rhs x := (rows.getD x.val default).rhs
  nonempty x := ⟨varAt rows B hfit x 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩

theorem layout_width (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B)
    (hsort : Sorted rows) (x : Fin rows.size) :
    ((layout rows B hfit hsort).support x).card = 3 := by
  simp [layout]

theorem slot_eq_varAt (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B)
    (hsort : Sorted rows) (x : Fin rows.size) (j : Fin 3) :
    slot (layout rows B hfit hsort) (layout_width rows B hfit hsort) x j =
      varAt rows B hfit x j := by
  symm
  apply congrFun (Finset.orderEmbOfFin_unique (layout_width rows B hfit hsort x) ?_ ?_) j
  · intro i
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  · exact varAt_strictMono rows B hfit hsort x

theorem sortAll_getD (rows : Array BaseRow) (x : Fin (sortAll rows).size) :
    (sortAll rows).getD x.val default = sortRow (rows.getD x.val default) := by
  have hi : x.val < rows.size := by simpa only [sortAll_size] using x.isLt
  simpa [x.isLt, hi] using sortAll_at rows x.val hi

theorem sortAll_fits (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B) :
    Fits (sortAll rows) B := by
  intro x
  change ((sortAll rows).getD x.val default).a < B ∧
    ((sortAll rows).getD x.val default).b < B ∧ ((sortAll rows).getD x.val default).c < B
  rw [sortAll_getD]
  let i := Fin.cast (sortAll_size rows) x
  have hh : (rows.getD x.val default).a < B ∧
      (rows.getD x.val default).b < B ∧ (rows.getD x.val default).c < B := hfit i
  have hx (j : ℕ) (hj : mentions (sortRow (rows.getD x.val default)) j) : j < B := by
    obtain (rfl | rfl | rfl) := (sortRow_mentions _ _).mp hj
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  exact ⟨hx _ (Or.inl rfl), hx _ (Or.inr (Or.inl rfl)), hx _ (Or.inr (Or.inr rfl))⟩

theorem sortAll_sorted (rows : Array BaseRow)
    (hd : ∀ j : ℕ, j < rows.size → (rows.getD j default).Distinct) : Sorted (sortAll rows) := by
  intro x
  change ((sortAll rows).getD x.val default).a < ((sortAll rows).getD x.val default).b ∧
    ((sortAll rows).getD x.val default).b < ((sortAll rows).getD x.val default).c
  rw [sortAll_getD]
  exact sortRow_strict _ (hd x.val (by simpa only [sortAll_size] using x.isLt))

end HaltingLCS.ConcreteBaseLayout

#print axioms HaltingLCS.ConcreteBaseLayout.layout_width
#print axioms HaltingLCS.ConcreteBaseLayout.slot_eq_varAt
#print axioms HaltingLCS.ConcreteBaseLayout.sortAll_fits
#print axioms HaltingLCS.ConcreteBaseLayout.sortAll_sorted
