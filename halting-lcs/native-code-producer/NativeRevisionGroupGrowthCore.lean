import NativeRevisionGroupBoundedSearch
import NativeRevisionConsequencesGrowthCore

/-! Eventual simultaneous witness growth for exact finite groups and
permutation degree. The same bounded permutation search supplies the
failure certificate for both bounds because the regular action of a group
of order d has degree exactly d. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionGroupSplit
open Search
open NativeRevisionConsequencesGrowthCore
open Nat.Partrec (Code)

/-- An exact finite quotient yields a nonempty, fixed-point-free marked
permutation witness by its regular action. This supplies positive
witness existence, not merely absence of small witnesses. -/
theorem positive_fixedpointfree_permutation {p : Wire}
    (h : finiteQuotient p.2.1 p.2.2) :
    ∃ (N : Type) (_ : Fintype N) (_ : Nonempty N) (u : ℕ → Equiv.Perm N),
      (∀ r ∈ p.2.1, ev u r = 1) ∧ (∀ x, ev u p.2.2 x ≠ x) := by
  classical
  obtain ⟨Q,hQ,hF,f,_,hm⟩ := h
  let : Group Q := hQ
  let : Finite Q := hF
  let : Fintype Q := Fintype.ofFinite Q
  let v : ℕ → Q := fun a => f (PresentedGroup.of a)
  obtain ⟨hR,hM⟩ := quotient_assignment p.2.1 p.2.2 f hm
  let ρ := Papers.LowTotalDegree.BCSHalting.HaltingMarkerRepresentation.leftRegular (Q := Q)
  refine ⟨Q,inferInstance,⟨1⟩,ρ ∘ v,?_,?_⟩
  · intro r hr
    rw [← ev_hom,show ev v r = 1 from hR r hr,map_one]
  · intro x hx
    rw [← ev_hom] at hx
    change ev v p.2.2 * x = x at hx
    exact hM (mul_right_cancel (hx.trans (one_mul x).symm))


theorem eventual_group_and_perm_growth {A : Type} [Primcodable A]
    (R : Code × ℕ → A) (hR : Computable R)
    (len : A → ℕ) (hlen : Computable len)
    (W : A → Wire) (hW : Computable W) (k : ℕ)
    (valid : ∀ c n, WireValid k (W (R (c,n))))
    (positive : ∀ c n, (Code.eval c n).Dom → finiteQuotient (W (R (c,n))).2.1 (W (R (c,n))).2.2)
    (negative : ∀ c n, ¬ (Code.eval c n).Dom → ¬ AcceptsRaw (W (R (c,n))))
    (B : ℕ → ℕ) (hB : Computable B) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ c m, (Code.eval c m).Dom ∧ len (R (c,m)) ≤ n ∧
      finiteQuotient (W (R (c,m))).2.1 (W (R (c,m))).2.2 ∧
      (∀ {Q : Type} [Fintype Q] [Group Q] (u : ℕ → Q),
        (∀ r ∈ (W (R (c,m))).2.1, ev u r = 1) →
        ev u (W (R (c,m))).2.2 ≠ 1 → B n < Fintype.card Q) ∧
      (∀ {P : Type} [Fintype P] (u : ℕ → Equiv.Perm P),
        (∀ r ∈ (W (R (c,m))).2.1, ev u r = 1) →
        ev u (W (R (c,m))).2.2 ≠ 1 → B n < Fintype.card P) := by
  let witness (a : A) (D : ℕ) := BoundedPerm (W a) D
  let cert (a : A × ℕ) := boundedFailure (W a.1,a.2)
  have hc : REPred cert := Partrec.comp boundedFailure_re
    ((hW.comp Computable.fst).pair Computable.snd)
  have hs (a : A) (D : ℕ) (hw : witness a D) : ¬ cert (a,D) :=
    fun h => (boundedFailure_iff (W a) D).mp h hw
  have hn (c : Code) (m D : ℕ) (h : ¬ (Code.eval c m).Dom) : cert (R (c,m),D) :=
    (boundedFailure_iff (W (R (c,m))) D).mpr fun hw => negative c m h (boundedPerm_accepts hw)
  obtain ⟨N,H⟩ := eventual_witness_gap R hR len hlen witness
    (fun a d D h => boundedPerm_mono (W a) d D h) cert hc hs hn B hB
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨c,m,hh,hl,hfail⟩ := H n hn
  refine ⟨c,m,hh,hl,positive c m hh,?_,?_⟩
  · intro Q _ _ u hu hm
    by_contra! hd
    exact hfail (bounded_group_to_perm (valid c m) hd u hu hm)
  · intro P _ u hu hm
    by_contra! hd
    exact hfail (bounded_arbitrary_perm (valid c m) hd u hu hm)

#print axioms positive_fixedpointfree_permutation
#print axioms eventual_group_and_perm_growth
end HaltingLCS.NativeRevisionGroupSplit
