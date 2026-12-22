import HaltingLCSLocalWeightedLayout
import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedRounding

/-! Exact identities in local solution groups yield actual finite
normal-closure certificates over the same four emitted row words used
in the weighted Hilbert–Schmidt estimates. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace HaltingLCS.LocalCertificates

open Finset Papers.LowTotalDegree.BCSHalting
open BaseGame BaseSlofstraReverse HaltingConjugacyWords
open HaltingLCSWeightedRounding BaseNormalClosureCertificate

variable {X V : Type} [DecidableEq V]
variable (D : Layout X V)
variable (L : ∀ x : X, Fin 3 ≃ {j // j ∈ D.support x})

abbrev Relator (V X : Type) := (Option V ⊕ V) ⊕ (X × Fin 4)
abbrev F (V : Type) := FreeGroup (Option V)

def gen (j : V) : F V := FreeGroup.of (some j)
def marker : F V := FreeGroup.of none

def rowName (x : X) (i : Fin 3) : V := (L x i).val

def relator : Relator V X → F V
  | .inl (.inl j) => FreeGroup.of j * FreeGroup.of j
  | .inl (.inr j) => marker * gen j * marker⁻¹ * (gen j)⁻¹
  | .inr ⟨x, r⟩ =>
    HaltingConjugacyWords.eval gen (rowWord (rowName D L x) r) *
      if rowSign (D.rhs x) r then marker else 1

abbrev P := PresentedGroup (Set.range (relator D L))

def q : F V →* P D L := PresentedGroup.mk _

theorem q_relator (r : Relator V X) : q D L (relator D L r) = 1 :=
  PresentedGroup.one_of_mem ⟨r, rfl⟩

def v (j : V) : P D L := q D L (gen j)

def J : P D L := q D L marker

theorem q_inv (j : Option V) :
    q D L (FreeGroup.of j) * q D L (FreeGroup.of j) = 1 := by
  simpa only [relator, map_mul] using q_relator D L (.inl (.inl j))

private theorem commute_of_commWord {G : Type} [Group G] (a b : G)
    (h : a * b * a⁻¹ * b⁻¹ = 1) : Commute a b := by
  change a * b = b * a
  have h₁ : a * b * a⁻¹ = b := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using congrArg (· * b) h
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (· * a) h₁

theorem q_central (j : V) : Commute (J D L) (v D L j) := by
  apply commute_of_commWord
  simpa only [J, v, relator, map_mul, map_inv] using q_relator D L (.inl (.inr j))

private theorem commute_of_two_inv {G : Type} [Group G] (a b : G)
    (ha : a * a = 1) (hb : b * b = 1) (h : a * b * a * b = 1) : Commute a b := by
  apply commute_of_commWord
  simpa only [inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb] using h

theorem q_pair (x : X) (i j : Fin 3) :
    Commute (v D L (rowName D L x i)) (v D L (rowName D L x j)) := by
  let g := v D L ∘ rowName D L x
  have pair : ∀ (r : Fin 4) (i j : Fin 3),
      rowWord (rowName D L x) r = [rowName D L x i, rowName D L x j,
        rowName D L x i, rowName D L x j] → r ≠ 0 → Commute (g i) (g j) := by
    intro r i j he hr
    apply commute_of_two_inv _ _ (q_inv D L (some _)) (q_inv D L (some _))
    simpa only [relator, hr, rowSign, ite_false, Bool.false_eq_true, he, map_mul, map_one, mul_one, gen,
      HaltingConjugacyWords.eval_cons, HaltingConjugacyWords.eval_nil, mul_assoc, g, v,
      Function.comp_apply] using q_relator D L (.inr (x, r))
  change Commute (g i) (g j)
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact pair 1 0 1 rfl (by decide)
  · exact pair 2 0 2 rfl (by decide)
  · exact (pair 1 0 1 rfl (by decide)).symm
  · exact Commute.refl _
  · exact pair 3 1 2 rfl (by decide)
  · exact (pair 2 0 2 rfl (by decide)).symm
  · exact (pair 3 1 2 rfl (by decide)).symm
  · exact Commute.refl _

theorem q_rowCommute (x : X) (i : V) (hi : i ∈ D.support x) (j : V)
    (hj : j ∈ D.support x) : Commute (v D L i) (v D L j) := by
  obtain ⟨i', hi'⟩ := (L x).surjective ⟨i, hi⟩
  obtain ⟨j', hj'⟩ := (L x).surjective ⟨j, hj⟩
  have ei : rowName D L x i' = i := congrArg Subtype.val hi'
  have ej : rowName D L x j' = j := congrArg Subtype.val hj'
  rw [← ei, ← ej]
  exact q_pair D L x i' j'

theorem row_list_nodup (x : X) : ([rowName D L x 0, rowName D L x 1,
    rowName D L x 2] : List V).Nodup := by
  have h : Function.Injective (rowName D L x) :=
    fun _ _ he => (L x).injective (Subtype.ext he)
  simp [h.ne (by decide : (0 : Fin 3) ≠ 1), h.ne (by decide : (0 : Fin 3) ≠ 2),
    h.ne (by decide : (1 : Fin 3) ≠ 2)]

theorem row_list_support (x : X) : ([rowName D L x 0, rowName D L x 1,
    rowName D L x 2] : List V).toFinset = D.support x := by
  ext j
  constructor
  · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl) <;> exact (L x _).property
  · intro h
    obtain ⟨i, hi⟩ := (L x).surjective ⟨j, h⟩
    have he : rowName D L x i = j := congrArg Subtype.val hi
    rw [← he, List.mem_toFinset]
    fin_cases i <;> simp

theorem q_rowProduct (x : X) :
    (D.support x).noncommProd (v D L)
      (fun i hi j hj _ => q_rowCommute D L x i hi j hj) =
        if D.rhs x then J D L else 1 := by
  let l := [rowName D L x 0, rowName D L x 1, rowName D L x 2]
  let C := if D.rhs x then J D L else 1
  have hC : C * C = 1 := by
    unfold C
    split
    · exact q_inv D L none
    · exact mul_one _
  have he := q_relator D L (.inr (x, 0))
  have hz : rowWord (rowName D L x) 0 =
      [rowName D L x 0, rowName D L x 1, rowName D L x 2] := rfl
  have hb : rowSign (D.rhs x) 0 = D.rhs x := by simp [rowSign]
  have hp : (l.map (v D L)).prod * C = 1 := by
    simpa only [relator, hz, hb, map_mul, apply_ite, map_one,
      HaltingConjugacyWords.eval_cons, HaltingConjugacyWords.eval_nil, v, J, l, C,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ite_mul, mul_ite] using he
  have hprod := mul_right_cancel (hp.trans hC.symm)
  have hh := Finset.noncommProd_toFinset l (v D L) (fun i hi j hj _ =>
    q_rowCommute D L x i ((row_list_support D L x) ▸ hi) j ((row_list_support D L x) ▸ hj))
    (row_list_nodup D L x)
  have hs : l.toFinset = D.support x := row_list_support D L x
  exact (Finset.noncommProd_congr hs (fun _ _ => rfl) _).symm.trans (hh.trans hprod)

def tautological : Model D (P D L) where
  val := v D L
  J := J D L
  J_inv := q_inv D L none
  central := q_central D L
  inv j := q_inv D L (some j)
  rowCommute := q_rowCommute D L
  rowProduct := q_rowProduct D L

def modelEval {G : Type} [Group G] (A : Model D G) : F V →* G :=
  FreeGroup.lift (fun j => j.elim A.J A.val)

@[simp] theorem modelEval_gen {G : Type} [Group G] (A : Model D G) (j : V) :
    modelEval D A (gen j) = A.val j :=
  FreeGroup.lift_apply_of

@[simp] theorem modelEval_marker {G : Type} [Group G] (A : Model D G) :
    modelEval D A marker = A.J :=
  FreeGroup.lift_apply_of

theorem certificate_of_model (w : F V)
    (h : ∀ {G : Type} [Group G] (A : Model D G), modelEval D A w = 1) :
    ∃ cert : List (Letter (F V) (Relator V X)), BaseNormalClosureCertificate.eval (relator D L) cert = w := by
  have hq : modelEval D (tautological D L) w = q D L w :=
    (FreeGroup.lift_unique (q D L) (fun j => by cases j <;> rfl)).symm
  exact exists_of_presented_eq_one (relator D L) w (hq.symm.trans (h (tautological D L)))

end HaltingLCS.LocalCertificates
