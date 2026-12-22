module

public import Papers.LowTotalDegree.BCSHalting.BaseSlofstraReverse
public import Papers.LowTotalDegree.BCSHalting.HaltingLinearCompiler
import Mathlib.Tactic

/-! Reverse interpretation of the involutory compiler. The finite chain
rows force commutation with each whole relator, including empty words. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLinearReverse

open Finset BaseSlofstraCompiler BaseSlofstraReverse HaltingLinearCompiler HaltingConjugacyWords

variable {I K G : Type} [DecidableEq I] [DecidableEq K] [Group G]
variable {rels : K → List I} {j : I} (A : Model (rowLayout rels j) G)

theorem xy_commute (i k : I) : Commute (A.val (.x i)) (A.val (.y k)) :=
  A.rowCommute (.inl (i,k)) (.x i) (by simp [rowLayout]) (.y k) (by simp [rowLayout])

set_option backward.isDefEq.respectTransparency false in
theorem binary_product (i k : I) : A.val (.x i) * A.val (.y k) = A.val (.b i k) := by
  let l : List (Var I K rels) := [.x i, .y k, .b i k]
  have hn : l.Nodup := by simp [l]
  have h := A.rowProduct (.inl (i, k))
  change l.toFinset.noncommProd A.val _ = 1 at h
  rw [Finset.noncommProd_toFinset l A.val _ hn] at h
  have h' : A.val (.x i) * A.val (.y k) * A.val (.b i k) = 1 := by
    simpa only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc] using h
  apply mul_right_cancel (b := A.val (.b i k))
  rw [h', A.inv]

variable (H : ∀ k, (conjugacy rels j k).Holds A.val)
include H

theorem swap (i : I) : A.val .s * A.val (.x i) * (A.val .s)⁻¹ = A.val (.y i) := by
  rw [inv_eq_of_mul_eq_one_right (A.inv .s)]
  exact H (.inl i)

theorem twist (i : I) : (A.val (.d false) * A.val (.d true)) * A.val (.x i) *
    (A.val (.d false) * A.val (.d true))⁻¹ = A.val (.x i) * A.val (.y i) := by
  have h₁ : A.val (.d false) * A.val (.z i) * A.val (.d false) = A.val (.b i i) :=
    H (.inr (.inl (i, false)))
  have h₂ : A.val (.d true) * A.val (.x i) * A.val (.d true) = A.val (.z i) :=
    H (.inr (.inl (i, true)))
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (A.inv (.d false)),
    inv_eq_of_mul_eq_one_right (A.inv (.d true))]
  calc
    _ = A.val (.d false) * (A.val (.d true) * A.val (.x i) * A.val (.d true)) *
        A.val (.d false) := by simp only [mul_assoc]
    _ = A.val (.b i i) := by rw [h₂, h₁]
    _ = _ := (binary_product A i i).symm

/-- The canonical intermediate variable is the conjugation by the suffix
of the relator beginning at that index. -/
theorem chain_suffix (r : K) (b : Bool) (i : ℕ) (hi : i ≤ (rels r).length) :
    A.val (midVar rels r b ⟨i, Nat.lt_succ_of_le hi⟩) =
      chain (fun x => A.val (.x x)) ((rels r).drop i) (A.val (.d b)) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [midVar, chain]
  | of_succ k hk ih =>
    have h := H (.inr (.inr (.inl ⟨r, b, ⟨k, hk⟩⟩)))
    change A.val (.x (rels r)[k]) *
      A.val (midVar rels r b ⟨k + 1, Nat.lt_succ_of_le hk⟩) *
      A.val (.x (rels r)[k]) =
      A.val (midVar rels r b ⟨k, Nat.lt_succ_of_le hk.le⟩) at h
    rw [List.drop_eq_getElem_cons hk, chain, ← ih]
    exact h.symm

theorem commute_relator (r : K) (b : Bool) :
    Commute (A.val (.d b)) (eval (fun x => A.val (.x x)) (rels r)) := by
  have h := chain_suffix A H r b 0 (Nat.zero_le _)
  simp only [midVar, true_or, ↓reduceIte, List.drop_zero] at h
  rw [chain_eq_conj _ (fun i => A.inv (.x i))] at h
  change A.val (.d b) * _ = _ * A.val (.d b)
  nth_rw 1 [h]
  rw [inv_mul_cancel_right]

/-- Every original involutory relator holds in the compiled group. -/
theorem relator_eq_one (r : K) : eval (fun x => A.val (.x x)) (rels r) = 1 :=
  force_relator _ _ (A.val .s) (A.val (.d false)) (A.val (.d true)) (rels r)
    (xy_commute A) (swap A H) (twist A H) (commute_relator A H r false)
    (commute_relator A H r true)

set_option backward.isDefEq.respectTransparency false in
/-- The designated sign is negated by conjugating with the fresh letter t. -/
theorem marker_flip :
    A.val .t * A.val (.x j) * (A.val .t)⁻¹ = A.J * A.val (.x j) := by
  let l : List (Var I K rels) := [.x j, .jprime]
  have hn : l.Nodup := by simp [l]
  have h := A.rowProduct (.inr ())
  change l.toFinset.noncommProd A.val _ = A.J at h
  rw [Finset.noncommProd_toFinset l A.val _ hn] at h
  have hp : A.val (.x j) * A.val .jprime = A.J := by
    simpa only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h
  rw [inv_eq_of_mul_eq_one_right (A.inv .t)]
  have hT : A.val .t * A.val (.x j) * A.val .t = A.val .jprime :=
    H (.inr (.inr (.inr ())))
  rw [hT, (A.central (.x j)).eq]
  apply mul_left_cancel (a := A.val (.x j))
  rw [hp, ← mul_assoc, A.inv, one_mul]

end Papers.LowTotalDegree.BCSHalting.HaltingLinearReverse
