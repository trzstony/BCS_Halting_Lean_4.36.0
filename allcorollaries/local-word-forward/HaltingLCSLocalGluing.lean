import Papers.LowTotalDegree.BCSHalting.BaseSlofstraAttainment

/-! Exact finite row solutions with already identical shared matrices
glue in the same star ring, with no condition on local auxiliary counts. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.LocalGluing

open Finset Papers.LowTotalDegree.BCSHalting BaseGame BaseSlofstraCompiler
open BaseSlofstraForward

variable {K N R : Type} {X V : K → Type}
variable [Ring R] [StarRing R]

def gluedLayout (D : ∀ k, Layout (X k) (V k)) (f : ∀ k, V k ↪ N) :
    Layout (Σ k, X k) N where
  support r := ((D r.1).support r.2).map (f r.1)
  rhs r := (D r.1).rhs r.2
  nonempty r := ((D r.1).nonempty r.2).map

noncomputable section

def gluedVal (D : ∀ k, Layout (X k) (V k)) (f : ∀ k, V k ↪ N)
    (A : ∀ k, Solution (D k) R) (z : N) : R := by
  classical
  exact if h : ∃ q : Σ k, V k, f q.1 q.2 = z then
    (A h.choose.1).val h.choose.2 else 1

theorem gluedVal_lookup (D : ∀ k, Layout (X k) (V k)) (f : ∀ k, V k ↪ N)
    (A : ∀ k, Solution (D k) R)
    (hA : ∀ k l i j, f k i = f l j → (A k).val i = (A l).val j)
    (k : K) (i : V k) : gluedVal D f A (f k i) = (A k).val i := by
  classical
  unfold gluedVal
  split
  · rename_i h
    exact hA _ _ _ _ h.choose_spec
  · rename_i h
    exact (h ⟨⟨k, i⟩, rfl⟩).elim

private theorem product_map {U : Type} (s : Finset U) (f : U ↪ N) (v : N → R)
    (p : ((s.map f : Finset N) : Set N).Pairwise (Function.onFun Commute v)) :
    (s.map f).noncommProd v p =
      s.noncommProd (fun j => v (f j)) (fun _ hj _ hk hne =>
        p (Finset.mem_map_of_mem _ hj) (Finset.mem_map_of_mem _ hk) (f.injective.ne hne)) := by
  simp only [Finset.noncommProd, Finset.map_val, Multiset.map_map, Function.comp_def]

def gluedSolution (D : ∀ k, Layout (X k) (V k)) (f : ∀ k, V k ↪ N)
    (A : ∀ k, Solution (D k) R)
    (hA : ∀ k l i j, f k i = f l j → (A k).val i = (A l).val j) :
    Solution (gluedLayout D f) R where
  val := gluedVal D f A
  reflects z := by
    classical
    unfold gluedVal
    split
    · rename_i h
      exact (A h.choose.1).reflects h.choose.2
    · exact reflect_one
  rowCommute r j hj k hk := by
    change j ∈ ((D r.1).support r.2).map (f r.1) at hj
    change k ∈ ((D r.1).support r.2).map (f r.1) at hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hk
    rw [gluedVal_lookup D f A hA, gluedVal_lookup D f A hA]
    exact (A r.1).rowCommute r.2 a ha b hb
  rowProduct r := by
    change (((D r.1).support r.2).map (f r.1)).noncommProd (gluedVal D f A) _ =
      signedOne R ((D r.1).rhs r.2)
    rw [product_map]
    exact (Finset.noncommProd_congr rfl (fun j _ => gluedVal_lookup D f A hA r.1 j) _).trans
      ((A r.1).rowProduct r.2)

theorem gluedSolution_lookup (D : ∀ k, Layout (X k) (V k)) (f : ∀ k, V k ↪ N)
    (A : ∀ k, Solution (D k) R) (hA : ∀ k l i j, f k i = f l j → (A k).val i = (A l).val j)
    (k : K) (i : V k) : (gluedSolution D f A hA).val (f k i) = (A k).val i :=
  gluedVal_lookup D f A hA k i

end

end HaltingLCS.LocalGluing
