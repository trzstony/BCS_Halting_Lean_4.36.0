module

public import Papers.LowTotalDegree.BCSHalting.TaggedVerifierValue
import Mathlib.Tactic

/-! Question relabelings need be bijective only on sampled pairs. Unused
labels can be assigned arbitrary measurements with no change in value. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.LiveVerifierQuestionValue

open QuantumParallelRepetition
open ThreeVariableVerifierCore (reindex)
open scoped BigOperators

variable {X Y X' Y' A B : Type}
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype A] [Fintype B]

open Classical in
local instance liveFintype (G : Game X Y A B) :
    Fintype {q : X × Y // 0 < G.questionWeight q.1 q.2} := Fintype.ofFinite _

structure LiveRelabel (G : Game X Y A B) (H : Game X' Y' A B) where
  forwardX : X → X'
  forwardY : Y → Y'
  backX : X' → X
  backY : Y' → Y
  left_inv : ∀ x y, 0 < G.questionWeight x y →
    backX (forwardX x) = x ∧ backY (forwardY y) = y
  right_inv : ∀ x y, 0 < H.questionWeight x y →
    forwardX (backX x) = x ∧ forwardY (backY y) = y
  forward_weight : ∀ x y, 0 < G.questionWeight x y →
    H.questionWeight (forwardX x) (forwardY y) = G.questionWeight x y
  back_weight : ∀ x y, 0 < H.questionWeight x y →
    G.questionWeight (backX x) (backY y) = H.questionWeight x y
  pred : ∀ x y, 0 < G.questionWeight x y → ∀ a b,
    H.predicate (forwardX x) (forwardY y) a b = G.predicate x y a b

variable {G : Game X Y A B} {H : Game X' Y' A B}

def LiveRelabel.symm (E : LiveRelabel G H) : LiveRelabel H G where
  forwardX := E.backX
  forwardY := E.backY
  backX := E.forwardX
  backY := E.forwardY
  left_inv := E.right_inv
  right_inv := E.left_inv
  forward_weight := E.back_weight
  back_weight := E.forward_weight
  pred x y h a b := by
    have hz : 0 < G.questionWeight (E.backX x) (E.backY y) := (E.back_weight x y h).symm ▸ h
    have he := E.pred (E.backX x) (E.backY y) hz a b
    obtain ⟨hx, hy⟩ := E.right_inv x y h
    rwa [hx, hy, eq_comm] at he

def LiveRelabel.pairEquiv (E : LiveRelabel G H) :
    {p : X × Y // 0 < G.questionWeight p.1 p.2} ≃
    {p : X' × Y' // 0 < H.questionWeight p.1 p.2} where
  toFun p := ⟨(E.forwardX p.val.1, E.forwardY p.val.2),
    (E.forward_weight _ _ p.property).symm ▸ p.property⟩
  invFun p := ⟨(E.backX p.val.1, E.backY p.val.2),
    (E.back_weight _ _ p.property).symm ▸ p.property⟩
  left_inv p := by
    obtain ⟨hx, hy⟩ := E.left_inv _ _ p.property
    exact Subtype.ext (Prod.ext hx hy)
  right_inv p := by
    obtain ⟨hx, hy⟩ := E.right_inv _ _ p.property
    exact Subtype.ext (Prod.ext hx hy)

def scoreAt (S : Strategy G) (x : X) (y : Y) : ℝ :=
  G.questionWeight x y * ∑ a : A, ∑ b : B,
    if G.predicate x y a b = true then S.outcomeProbability x y a b else 0

open Classical in
theorem win_live (S : Strategy G) :
    S.winProbability = ∑ p : {p : X × Y // 0 < G.questionWeight p.1 p.2},
      scoreAt S p.val.1 p.val.2 := by
  have hs : (∑ p : {p : X × Y // 0 < G.questionWeight p.1 p.2}, scoreAt S p.val.1 p.val.2) =
      ∑ p ∈ (Finset.univ.filter (fun p : X × Y => 0 < G.questionWeight p.1 p.2)),
        scoreAt S p.1 p.2 := by
    simpa using (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (X × Y)))
      (p := fun p : X × Y => 0 < G.questionWeight p.1 p.2) (fun p => scoreAt S p.1 p.2))
  rw [hs]
  have he : (Finset.univ.filter (fun p : X × Y => 0 < G.questionWeight p.1 p.2)).sum
      (fun p => scoreAt S p.1 p.2) = ∑ p : X × Y, scoreAt S p.1 p.2 := by
    apply Finset.sum_filter_of_ne
    intro p _ hp
    by_contra! hn
    apply hp
    unfold scoreAt
    rw [le_antisymm hn (G.weight_nonneg p.1 p.2), zero_mul]
  rw [he, Fintype.sum_prod_type]
  rfl

theorem reindex_win (E : LiveRelabel G H) (T : Strategy H) :
    (reindex G T E.forwardX E.forwardY).winProbability = T.winProbability := by
  rw [win_live, win_live]
  apply Fintype.sum_equiv E.pairEquiv
  intro p
  change scoreAt (reindex G T E.forwardX E.forwardY) p.val.1 p.val.2 =
    scoreAt T (E.forwardX p.val.1) (E.forwardY p.val.2)
  unfold scoreAt
  rw [E.forward_weight _ _ p.property]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [E.pred _ _ p.property]
  rfl

theorem value_eq (E : LiveRelabel G H) : entangledValue G = entangledValue H := by
  unfold entangledValue
  congr 1
  ext w
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨reindex H S E.backX E.backY, reindex_win E.symm S⟩
  · rintro ⟨T, rfl⟩
    exact ⟨reindex G T E.forwardX E.forwardY, reindex_win E T⟩

end Papers.LowTotalDegree.BCSHalting.LiveVerifierQuestionValue
