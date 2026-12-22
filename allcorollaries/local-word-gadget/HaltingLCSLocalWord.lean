import Papers.LowTotalDegree.BCSHalting.HaltingLinearReverse
import Papers.LowTotalDegree.BCSHalting.HaltingGroupWitness
import Papers.LowTotalDegree.BCSHalting.BaseRowOrder

/-! One homogeneous word system from Halting-LCS §9.1 Steps 1–2.
There is no marker equation in this local system. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace HaltingLCS.LocalWord

open Finset
open Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSlofstraCompiler BaseSlofstraReverse HaltingConjugacyWords
open scoped BigOperators

variable {I G : Type} [DecidableEq I] [Group G]

/-- Intermediate positions are strictly internal to the finite chain. -/
abbrev InnerPos (n : ℕ) := {j : Fin (n + 1) // 0 < j.val ∧ j.val < n}

inductive Var (I : Type) (n : ℕ)
  | x : I → Var I n
  | y : I → Var I n
  | b : I → I → Var I n
  | s : Var I n
  | d : Bool → Var I n
  | z : I → Var I n
  | mid : Bool → InnerPos n → Var I n
  deriving DecidableEq, Fintype

abbrev ConjIdx (I : Type) (n : ℕ) := I ⊕ ((I × Bool) ⊕ (Bool × Fin n))
abbrev LVar (I : Type) (n : ℕ) := FinalVar (Var I n) (ConjIdx I n)
abbrev LRow (I : Type) (n : ℕ) := FinalRow (I × I) (Var I n) (ConjIdx I n)

def coreRows (w : List I) : Layout (I × I) (Var I w.length) where
  support ik := {.x ik.1, .y ik.2, .b ik.1 ik.2}
  rhs _ := false
  nonempty ik := ⟨.x ik.1, by simp⟩

def atPosition (n : ℕ) (b : Bool) (i : Fin (n + 1)) : Var I n :=
  if hi : 0 < i.val ∧ i.val < n then .mid b ⟨i, hi⟩ else .d b

def conditions (w : List I) : ConjIdx I w.length → Conjugacy (Var I w.length)
  | .inl i => ⟨.s, .x i, .y i⟩
  | .inr (.inl (i, true)) => ⟨.d true, .x i, .z i⟩
  | .inr (.inl (i, false)) => ⟨.d false, .z i, .b i i⟩
  | .inr (.inr (b, i)) => ⟨.x (w.get i), atPosition w.length b i.succ,
                           atPosition w.length b i.castSucc⟩

def layout (w : List I) : Layout (LRow I w.length) (LVar I w.length) :=
  compile (coreRows w) (conditions w)

def publicName (w : List I) (i : I) : LVar I w.length := .old (.old (.x i))

theorem publicName_injective (w : List I) : Function.Injective (publicName w) := by
  intro i j h
  simpa only [publicName, SixVar.old.injEq, NiceVar.old.injEq, Var.x.injEq] using h

theorem core_binary_product {w : List I} (A : Model (coreRows w) G) (i k : I) :
    A.val (.x i) * A.val (.y k) = A.val (.b i k) := by
  let l : List (Var I w.length) := [.x i, .y k, .b i k]
  have hn : l.Nodup := by simp [l]
  have h := A.rowProduct (i, k)
  change l.toFinset.noncommProd A.val _ = 1 at h
  rw [Finset.noncommProd_toFinset l A.val _ hn] at h
  have h' : A.val (.x i) * A.val (.y k) * A.val (.b i k) = 1 := by
    simpa only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc] using h
  apply mul_right_cancel (b := A.val (.b i k))
  rw [h', A.inv]

/-- Generic chain argument from HaltingLinearReverse, with no dummy
marker and no unused endpoint variables. -/
theorem chain_suffix {w : List I} (A : Model (coreRows w) G)
    (H : ∀ c, (conditions w c).Holds A.val)
    (b : Bool) (i : ℕ) (hi : i ≤ w.length) :
    A.val (atPosition w.length b ⟨i, Nat.lt_succ_of_le hi⟩) =
      chain (fun x => A.val (.x x)) (w.drop i) (A.val (.d b)) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [atPosition, chain]
  | of_succ k hk ih =>
    have h := H (.inr (.inr (b, ⟨k, hk⟩)))
    change A.val (.x w[k]) * A.val (atPosition w.length b ⟨k + 1, Nat.lt_succ_of_le hk⟩) *
      A.val (.x w[k]) = A.val (atPosition w.length b ⟨k, Nat.lt_succ_of_le hk.le⟩) at h
    rw [List.drop_eq_getElem_cons hk, chain, ← ih]
    exact h.symm

theorem word_commutes {w : List I} (A : Model (coreRows w) G)
    (H : ∀ c, (conditions w c).Holds A.val) (b : Bool) :
    Commute (A.val (.d b)) (eval (fun x => A.val (.x x)) w) := by
  have h := chain_suffix A H b 0 (Nat.zero_le _)
  simp only [atPosition, lt_self_iff_false, false_and, dite_false, List.drop_zero] at h
  rw [chain_eq_conj _ (fun i => A.inv (.x i))] at h
  change A.val (.d b) * _ = _ * A.val (.d b)
  nth_rw 1 [h]
  rw [inv_mul_cancel_right]

theorem core_word {w : List I} (A : Model (coreRows w) G)
    (H : ∀ c, (conditions w c).Holds A.val) :
    eval (fun i => A.val (.x i)) w = 1 := by
  have hCross (i k : I) : Commute (A.val (.x i)) (A.val (.y k)) :=
    A.rowCommute (i, k) (.x i) (by simp [coreRows]) (.y k) (by simp [coreRows])
  have hSwap (i : I) : A.val .s * A.val (.x i) * (A.val .s)⁻¹ = A.val (.y i) := by
    rw [inv_eq_of_mul_eq_one_right (A.inv .s)]
    exact H (.inl i)
  have hTwist (i : I) :
      (A.val (.d false) * A.val (.d true)) * A.val (.x i) *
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
      _ = _ := (core_binary_product A i i).symm
  exact force_relator _ _ (A.val .s) (A.val (.d false)) (A.val (.d true)) w
    hCross hSwap hTwist (word_commutes A H false) (word_commutes A H true)

/-- In every exact interpretation of the emitted homogeneous triples,
the original word evaluates to one. -/
theorem compiled_word {w : List I} (A : Model (layout w) G) :
    eval (fun i => A.val (publicName w i)) w = 1 :=
  core_word (restrictCompiled (conditions w) A)
    (restrictCompiled_conjugacies (conditions w) A)

theorem signed_eq_involutory (f : I → G) (h : ∀ i, f i * f i = 1)
    (w : HaltingGroupWitness.Word I) :
    HaltingGroupWitness.value f w = eval f (w.map Prod.fst) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    cases b <;> simp [HaltingGroupWitness.value_cons, ih, inv_eq_of_mul_eq_one_right (h i)]

theorem compiled_signed_word {w : HaltingGroupWitness.Word I}
    (A : Model (layout (w.map Prod.fst)) G) :
    HaltingGroupWitness.value (fun i => A.val (publicName (w.map Prod.fst) i)) w = 1 := by
  rw [signed_eq_involutory _ (fun i => A.inv (publicName (w.map Prod.fst) i))]
  exact compiled_word A

theorem triple_card {J : Type} [DecidableEq J] (T : Triple J) : T.support.card = 3 := by
  simp [Triple.support, T.ab, T.ac, T.bc]

theorem row_support_card (w : List I) (r : LRow I w.length) :
    ((layout w).support r).card = 3 := by
  rcases r with ((ik | ex) | ex)
  · simp [layout, compile, sixLayout, niceLayout, adjoin, coreRows]
  · simp [layout, compile, sixLayout, niceLayout, adjoin, triple_card]
  · simp [layout, compile, sixLayout, adjoin, triple_card]

theorem row_rhs (w : List I) (r : LRow I w.length) :
    (layout w).rhs r = false := by
  rcases r with ((ik | ex) | ex) <;> rfl

/-- All auxiliaries, including the Slofstra doublings, stay private. -/
def readPublic (w : List I) : LVar I w.length → Option I
  | .old (.old (.x i)) => some i
  | _ => none

theorem readPublic_name (w : List I) (i : I) : readPublic w (publicName w i) = some i := rfl

theorem readPublic_eq_some (w : List I) (v : LVar I w.length) (i : I) :
    readPublic w v = some i ↔ v = publicName w i := by
  cases v with
  | old v =>
    cases v with
    | old v => cases v <;> simp [readPublic, publicName]
    | _ => simp [readPublic, publicName]
  | aux k j => simp [readPublic, publicName]

/-- Distinct word indices tag all private names. The right summand
cannot collide with a shared original generator. -/
abbrev Aux (w : List I) := {v : LVar I w.length // readPublic w v = none}
abbrev FamilyName {K : Type} (w : K → List I) := I ⊕ (Σ k : K, Aux (w k))

def familyName {K : Type} (w : K → List I) (k : K) (v : LVar I (w k).length) :
    FamilyName w :=
  if h : readPublic (w k) v = none then .inr ⟨k, v, h⟩
  else .inl ((readPublic (w k) v).get (Option.isSome_iff_ne_none.mpr h))

theorem familyName_public {K : Type} (w : K → List I) (k : K) (i : I) :
    familyName w k (publicName (w k) i) = .inl i := by simp [familyName, readPublic_name]

theorem familyName_private {K : Type} (w : K → List I) (k : K) (v : Aux (w k)) :
    familyName w k v.val = .inr ⟨k, v⟩ := by
  simp [familyName, v.property]

theorem family_private_disjoint {K : Type} (w : K → List I) {k l : K} (hkl : k ≠ l)
    (v : Aux (w k)) (u : Aux (w l)) : familyName w k v.val ≠ familyName w l u.val := by
  rw [familyName_private, familyName_private]
  intro h
  exact hkl (congrArg Sigma.fst (Sum.inr.inj h))

theorem familyName_injective {K : Type} (w : K → List I) (k : K) :
    Function.Injective (familyName w k) := by
  intro u v h
  cases hu : readPublic (w k) u with
  | none =>
    rw [familyName_private w k ⟨u, hu⟩] at h
    cases hv : readPublic (w k) v with
    | none =>
      rw [familyName_private w k ⟨v, hv⟩] at h
      have h' := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
      exact congrArg Subtype.val (eq_of_heq h')
    | some j =>
      rw [(readPublic_eq_some (w k) v j).mp hv, familyName_public] at h
      cases h
  | some i =>
    rw [(readPublic_eq_some (w k) u i).mp hu, familyName_public] at h
    cases hv : readPublic (w k) v with
    | none =>
      rw [familyName_private w k ⟨v, hv⟩] at h
      cases h
    | some j =>
      rw [(readPublic_eq_some (w k) v j).mp hv, familyName_public] at h
      exact ((readPublic_eq_some (w k) u i).mp hu).trans
        ((congrArg (publicName (w k)) (Sum.inl.inj h)).trans ((readPublic_eq_some (w k) v j).mp hv).symm)

end HaltingLCS.LocalWord
