import NativePackedActiveSoundness
import LiteralRowCopy
import SerializerPositive

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3500
open scoped BigOperators

/-! Exact literal copies of a weighted row list. Matching rational
values suffices for matching integer ceiling multiplicities; neither the
numerator encoding nor the row spelling is silently normalized. -/
namespace HaltingLCS.NativePackedActive

open Matrix Finset Papers.LowTotalDegree.BCSHalting
open ExplicitCompiler ConcreteBaseLayout SortedBaseRows WeightedRowCopy

noncomputable section

theorem copies_congr_realValue (n : ℕ) (p q : Weight) (hp : 0 < p.den) (hq : 0 < q.den)
    (h : Weight.realValue p = Weight.realValue q) : copies n p = copies n q := by
  have hc (w : Weight) (hw : 0 < w.den) (c : ℕ) :
      copies n w ≤ c ↔ (n : ℝ) * Weight.realValue w ≤ (c : ℝ) := by
    have hd : 0 < (w.den : ℝ) := by exact_mod_cast hw
    rw [copies, ceilDiv_le_iff hw, Weight.realValue, ← mul_div_assoc, div_le_iff₀ hd,
      mul_comm (c : ℝ)]
    exact_mod_cast (Iff.rfl : n * w.num ≤ w.den * c ↔ n * w.num ≤ w.den * c)
  apply le_antisymm
  · apply (hc p hp _).mpr
    rw [h]
    exact (hc q hq _).mp le_rfl
  · apply (hc q hq _).mpr
    rw [← h]
    exact (hc p hp _).mp le_rfl

section Copies

variable {X V : Type} [Fintype X]
variable (source : BaseGame.Layout X V) (weight : X → Weight)
variable (rs : List (BaseRow × Weight)) (B : ℕ)

structure WeightedActiveFidelity where
  rowEquiv : Fin rs.length ≃ X
  nameAt : Fin B ↪ V
  payload (i : Fin rs.length) :
    ∃ a b c : Fin B,
      (rs.get i).1 = ⟨a.val,b.val,c.val,source.rhs (rowEquiv i)⟩ ∧
      ({a,b,c} : Finset (Fin B)).map nameAt = source.support (rowEquiv i)
  width (x : X) : (source.support x).card = 3
  denominator_pos (i : Fin rs.length) : 0 < (rowWeight rs i).den
  source_denominator_pos (x : X) : 0 < (weight x).den
  mass (i : Fin rs.length) : Weight.realValue (rowWeight rs i) = Weight.realValue (weight (rowEquiv i))

def literalCopyArray : Array BaseRow := (uniformize rs).toArray

def literalCopyAt (i : Fin (literalCopyArray rs).size) :
    Occurrence (WeightedRowCopy.multiplicity (rowWeight rs)) :=
  literalEquiv rs (i.cast (by simp [literalCopyArray]))

theorem literalCopyArray_row (i : Fin (literalCopyArray rs).size) :
    (literalCopyArray rs).getD i.val default = (rs.get (literalCopyAt rs i).1).1 := by
  have hi : i.val < (uniformize rs).length := by simpa [literalCopyArray] using i.isLt
  have h := literal_row rs (⟨i.val,hi⟩ : Fin (uniformize rs).length)
  have hg : (literalCopyArray rs).getD i.val default = (uniformize rs)[i.val] := by
    change (uniformize rs).toArray.getD i.val default = _
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_eq_getElem hi, Option.getD_some]
  exact hg.trans h

variable {source weight rs B}
variable (F : WeightedActiveFidelity source weight rs B)
include F

theorem WeightedActiveFidelity.copies_eq (i : Fin rs.length) :
    WeightedRowCopy.multiplicity (rowWeight rs) i = WeightedRowCopy.multiplicity weight (F.rowEquiv i) := by
  unfold WeightedRowCopy.multiplicity
  rw [Fintype.card_congr F.rowEquiv]
  exact copies_congr_realValue _ _ _ (F.denominator_pos i)
    (F.source_denominator_pos (F.rowEquiv i)) (F.mass i)

def WeightedActiveFidelity.copyEquiv :
    Fin (literalCopyArray rs).size ≃ Occurrence (WeightedRowCopy.multiplicity weight) :=
  ((finCongr (by simp [literalCopyArray])).trans (literalEquiv rs)).trans
    (Equiv.sigmaCongr F.rowEquiv fun i => finCongr (F.copies_eq i))

theorem WeightedActiveFidelity.copy_payload (i : Fin (literalCopyArray rs).size) :
    ∃ a b c : Fin B,
      (literalCopyArray rs).getD i.val default = ⟨a.val,b.val,c.val,source.rhs (F.copyEquiv i).1⟩ ∧
      ({a,b,c} : Finset (Fin B)).map F.nameAt = source.support (F.copyEquiv i).1 := by
  change ∃ a b c : Fin B,
      (literalCopyArray rs).getD i.val default =
        ⟨a.val,b.val,c.val,source.rhs (F.rowEquiv (literalCopyAt rs i).1)⟩ ∧
      ({a,b,c} : Finset (Fin B)).map F.nameAt = source.support (F.rowEquiv (literalCopyAt rs i).1)
  rw [literalCopyArray_row]
  exact F.payload (literalCopyAt rs i).1

theorem WeightedActiveFidelity.copy_fit : Fits (literalCopyArray rs) B := by
  intro i
  obtain ⟨a,b,c,he,_⟩ := F.copy_payload i
  change ((literalCopyArray rs).getD i.val default).a < B ∧
    ((literalCopyArray rs).getD i.val default).b < B ∧ ((literalCopyArray rs).getD i.val default).c < B
  rw [he]
  exact ⟨a.isLt,b.isLt,c.isLt⟩

omit F in
private theorem three_fin_distinct {B : ℕ} (a b c : Fin B)
    (hcard : ({a,b,c} : Finset (Fin B)).card = 3) :
    a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val := by
  have hne (x y : Fin B) : ({x,y} : Finset (Fin B)).card ≠ 3 := by
    rcases card_pair_eq_one_or_two (a := x) (b := y) with hp | hp <;> omega
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have h' : a = b := Fin.ext h
    subst b
    exact hne a c (by simpa using hcard)
  · have h' : a = c := Fin.ext h
    subst c
    have hs : ({a,b,a} : Finset (Fin B)) = {a,b} := by ext z; simp [or_comm]
    rw [hs] at hcard
    exact hne a b hcard
  · have h' : b = c := Fin.ext h
    subst c
    exact hne a b (by simpa using hcard)

theorem WeightedActiveFidelity.copy_distinct :
    ∀ j : ℕ, j < (literalCopyArray rs).size →
      ((literalCopyArray rs).getD j default).Distinct := by
  intro j hj
  obtain ⟨a,b,c,he,hS⟩ := F.copy_payload ⟨j,hj⟩
  rw [he]
  apply three_fin_distinct
  rw [← card_map (f := F.nameAt), hS]
  exact F.width _

theorem WeightedActiveFidelity.copy_support (i : Fin (literalCopyArray rs).size) :
    (Finset.univ.image (varAt (literalCopyArray rs) B F.copy_fit i)).map F.nameAt =
      source.support (F.copyEquiv i).1 := by
  obtain ⟨a,b,c,he,hS⟩ := F.copy_payload i
  have ha : varAt (literalCopyArray rs) B F.copy_fit i 0 = a := by
    apply Fin.ext
    simp [varAt,boardVar,he]
  have hb : varAt (literalCopyArray rs) B F.copy_fit i 1 = b := by
    apply Fin.ext
    simp [varAt,boardVar,he]
  have hc : varAt (literalCopyArray rs) B F.copy_fit i 2 = c := by
    apply Fin.ext
    simp [varAt,boardVar,he]
  have hImage : Finset.univ.image (varAt (literalCopyArray rs) B F.copy_fit i) = {a,b,c} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp [ha,hb,hc]
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0,ha⟩
      · exact ⟨1,hb⟩
      · exact ⟨2,hc⟩
  rw [hImage]
  exact hS

theorem WeightedActiveFidelity.copy_rhs (i : Fin (literalCopyArray rs).size) :
    ((literalCopyArray rs).getD i.val default).rhs = source.rhs (F.copyEquiv i).1 := by
  obtain ⟨_,_,_,he,_⟩ := F.copy_payload i
  exact congrArg BaseRow.rhs he

/-- Reuse the existing positive serializer proof, including its checked
handling of within-row sorting. -/
def WeightedActiveFidelity.copiedPositive :
    HaltingLCS.Positive.PositiveSerializerFidelity (copied source (WeightedRowCopy.multiplicity weight))
      (sortAll (literalCopyArray rs)) B :=
  HaltingLCS.Positive.serializerFidelity_of_raw _ _ B F.copy_fit F.copy_distinct
    F.copyEquiv F.nameAt F.copy_support F.copy_rhs

/-- The positive fidelity's row function is in fact the literal copied
row equivalence. The name map remains an injection, not a bijection. -/
def WeightedActiveFidelity.copiedActive :
    ActiveFidelity (copied source (WeightedRowCopy.multiplicity weight)) (sortAll (literalCopyArray rs)) B := by
  let g := F.copiedPositive
  let e := (finCongr (sortAll_size (literalCopyArray rs))).trans F.copyEquiv
  exact ⟨g.fit,g.sorted,e,g.nameAt,g.support_eq,g.rhs_eq⟩

theorem WeightedActiveFidelity.copied_positive_solution (k : ℕ)
    (hRaw : Nonempty (Fin (literalCopyArray rs).size))
    (h : ∃ m, 0 < m ∧ Nonempty (BaseGame.OperatorSolution (copied source (WeightedRowCopy.multiplicity weight)) m)) :
    ∃ m, 0 < m ∧ Nonempty (HaltingLCS.Positive.LiteralSolution (orderedEmit (literalCopyArray rs) k) m) := by
  let : Nonempty (Fin (sortAll (literalCopyArray rs)).size) :=
    ⟨(finCongr (sortAll_size (literalCopyArray rs))).symm (Classical.choice hRaw)⟩
  exact HaltingLCS.Positive.serializer_literal_solution_of_base_operator F.copiedPositive k h

end Copies

end
end HaltingLCS.NativePackedActive

#print axioms HaltingLCS.NativePackedActive.copies_congr_realValue
#print axioms HaltingLCS.NativePackedActive.WeightedActiveFidelity.copiedActive
#print axioms HaltingLCS.NativePackedActive.WeightedActiveFidelity.copied_positive_solution
