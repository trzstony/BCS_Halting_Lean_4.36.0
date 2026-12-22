import CeilingRowCopy
import Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore
import Mathlib.Data.List.FinRange

/-! Identify the analytical Sigma row-copy space with the actual ordinary
list returned by ExplicitCompiler.uniformize, preserving literal indices. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped BigOperators

namespace HaltingLCS.WeightedRowCopy

open ExplicitCompiler Finset QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting

variable {α : Type}

def rowWeight (rows : List (α × Weight)) (x : Fin rows.length) : Weight := rows[x.val].2

def tagged (rows : List (α × Weight)) :
    List (Occurrence (multiplicity (rowWeight rows))) :=
  (List.finRange rows.length).sigma fun x => List.finRange (multiplicity (rowWeight rows) x)

theorem tagged_nodup (rows : List (α × Weight)) : (tagged rows).Nodup :=
  (List.nodup_finRange _).sigma (fun _ => List.nodup_finRange _)

theorem mem_tagged (rows : List (α × Weight)) (a : Occurrence (multiplicity (rowWeight rows))) :
    a ∈ tagged rows := by
  rcases a with ⟨x, i⟩
  exact List.mem_flatMap.mpr ⟨x, List.mem_finRange _, List.mem_map_of_mem (List.mem_finRange _)⟩

theorem uniformize_eq_tagged_map (rows : List (α × Weight)) :
    uniformize rows = (tagged rows).map (fun z => rows[z.1.val].1) := by
  have hself : (List.finRange rows.length).map (fun x => rows[x.val]) = rows :=
    List.ofFn_eq_map.symm.trans List.ofFn_getElem
  have h (x : Fin rows.length) :
      (List.map (fun (z : Occurrence (multiplicity (rowWeight rows))) => rows[z.1.val].1)
        ((List.finRange (multiplicity (rowWeight rows) x)).map (Sigma.mk x))) =
      List.replicate (copies rows.length rows[x.val].2) rows[x.val].1 := by
    rw [List.map_map]
    change (List.finRange _).map (fun _ => rows[x.val].1) = _
    rw [List.map_const', List.length_finRange]
    simp [rowWeight, multiplicity]
  simp only [tagged, List.sigma, List.map_flatMap]
  simp_rw [h]
  unfold uniformize
  conv_lhs => enter [2]; rw [← hself]
  rw [List.flatMap_map]

theorem length_tagged (rows : List (α × Weight)) :
    (uniformize rows).length = (tagged rows).length := by rw [uniformize_eq_tagged_map, List.length_map]

noncomputable def literalEquiv (rows : List (α × Weight)) :
    Fin (uniformize rows).length ≃ Occurrence (multiplicity (rowWeight rows)) :=
  (finCongr (length_tagged rows)).trans (Equiv.ofBijective (tagged rows).get
    ⟨(tagged_nodup rows).injective_get, fun a => List.mem_iff_get.mp (mem_tagged rows a)⟩)

theorem literal_row (rows : List (α × Weight)) (i : Fin (uniformize rows).length) :
    (uniformize rows)[i.val] = rows[(literalEquiv rows i).1.val].1 := by
  have h := congrArg (fun s : List α => s[i.val]?) (uniformize_eq_tagged_map rows)
  have hi : i.val < (tagged rows).length := (length_tagged rows) ▸ i.isLt
  change (uniformize rows)[i.val] = rows[((tagged rows).get ⟨i.val, hi⟩).1.val].1
  simpa [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hi, List.get_eq_getElem] using h

variable {X X' Y A B : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype A] [Fintype B]

theorem value_row_equiv {G : Game X Y A B} {G' : Game X' Y A B}
    (e : X ≃ X') (hw : ∀ x y, G'.questionWeight (e x) y = G.questionWeight x y)
    (ha : ∀ x y a b, G'.predicate (e x) y a b = G.predicate x y a b) :
    entangledValue G = entangledValue G' := by
  have hMove {T U : Type} [Fintype T] [Fintype U] {H : Game T Y A B} {H' : Game U Y A B}
      (f : T ≃ U) (hw' : ∀ x y, H'.questionWeight (f x) y = H.questionWeight x y)
      (ha' : ∀ x y a b, H'.predicate (f x) y a b = H.predicate x y a b)
      (S : Strategy H') :
      (ThreeVariableVerifierCore.reindex H S f id).winProbability = S.winProbability := by
    unfold Strategy.winProbability
    apply Fintype.sum_equiv f
    intro x
    apply Finset.sum_congr rfl
    intro y _
    rw [← hw' x y]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [← ha' x y a b]
    rfl
  unfold entangledValue
  congr 1
  ext a
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨ThreeVariableVerifierCore.reindex G' S e.symm id, hMove e.symm ?_ ?_ S⟩
    · intro x y
      simpa using (hw (e.symm x) y).symm
    · intro x y a b
      simpa using (ha (e.symm x) y a b).symm
  · rintro ⟨S, rfl⟩
    exact ⟨ThreeVariableVerifierCore.reindex G S e id, hMove e hw ha S⟩

variable {V : Type} [Fintype V] [DecidableEq V]

def layoutOfRows (rows : List α) (support : α → Finset V) (rhs : α → Bool)
    (hS : ∀ a, (support a).Nonempty) : BaseGame.Layout (Fin rows.length) V where
  support x := support rows[x.val]
  rhs x := rhs rows[x.val]
  nonempty x := hS rows[x.val]

theorem literal_support (rows : List (α × Weight)) (support : α → Finset V) (rhs : α → Bool)
    (hS : ∀ a, (support a).Nonempty) (i : Fin (uniformize rows).length) :
    (layoutOfRows (uniformize rows) support rhs hS).support i =
      (copied (layoutOfRows rows (support ∘ Prod.fst) (rhs ∘ Prod.fst)
        (fun _ => hS _)) (multiplicity (rowWeight rows))).support (literalEquiv rows i) :=
  congrArg support (literal_row rows i)

theorem literal_rhs (rows : List (α × Weight)) (support : α → Finset V) (rhs : α → Bool)
    (hS : ∀ a, (support a).Nonempty) (i : Fin (uniformize rows).length) :
    (layoutOfRows (uniformize rows) support rhs hS).rhs i =
      (copied (layoutOfRows rows (support ∘ Prod.fst) (rhs ∘ Prod.fst)
        (fun _ => hS _)) (multiplicity (rowWeight rows))).rhs (literalEquiv rows i) :=
  congrArg rhs (literal_row rows i)

theorem literal_value (rows : List (α × Weight)) [Nonempty (Fin (uniformize rows).length)]
    [Nonempty (Occurrence (multiplicity (rowWeight rows)))]
    (support : α → Finset V) (rhs : α → Bool) (hS : ∀ a, (support a).Nonempty) :
    entangledValue (BaseGame.game (layoutOfRows (uniformize rows) support rhs hS)) =
      entangledValue (BaseGame.game (copied (layoutOfRows rows (support ∘ Prod.fst) (rhs ∘ Prod.fst)
        (fun _ => hS _)) (multiplicity (rowWeight rows)))) := by
  apply value_row_equiv (literalEquiv rows)
  · intro x j
    simp only [BaseGame.game, BaseGame.mass_real]
    rw [← literal_support rows support rhs hS, Fintype.card_congr (literalEquiv rows).symm]
  · intro x j a b
    apply Bool.eq_iff_iff.mpr
    simp only [BaseGame.game, BaseGame.accept, decide_eq_true_eq]
    unfold BaseGame.legal
    rw [← literal_support rows support rhs hS, ← literal_rhs rows support rhs hS]

theorem literal_nonempty (rows : List (α × Weight))
    (h : Nonempty (Occurrence (multiplicity (rowWeight rows)))) :
    Nonempty (Fin (uniformize rows).length) :=
  h.map (literalEquiv rows).symm

theorem uniformize_row_count (rows : List (α × Weight))
    (hd : ∀ x, 0 < (rowWeight rows x).den)
    (hp : ∑ x, Weight.realValue (rowWeight rows x) = 1) :
    rows.length ≤ (uniformize rows).length ∧ (uniformize rows).length ≤ 2 * rows.length := by
  have h := occurrence_card_bounds (rowWeight rows) hd hp
  rw [← Fintype.card_congr (literalEquiv rows)] at h
  simpa using h

theorem literal_ceiling_value_gap (rows : List (α × Weight)) [Nonempty (Fin rows.length)]
    (support : α → Finset V) (rhs : α → Bool) (hS : ∀ a, (support a).Nonempty)
    (hd : ∀ x, 0 < (rowWeight rows x).den) (hpos : ∀ x, 0 < (rowWeight rows x).num)
    (hp : ∑ x, Weight.realValue (rowWeight rows x) = 1) {g : ℝ}
    (hgap : entangledValue (weighted
      (layoutOfRows rows (support ∘ Prod.fst) (rhs ∘ Prod.fst) (fun _ => hS _))
      (Weight.realValue ∘ rowWeight rows) (fun _ => weight_nonneg _) hp) ≤ 1 - g) :
    letI := literal_nonempty rows (occurrences_nonempty (rowWeight rows) hd hpos)
    entangledValue (BaseGame.game (layoutOfRows (uniformize rows) support rhs hS)) ≤ 1 - g / 2 := by
  letI := literal_nonempty rows (occurrences_nonempty (rowWeight rows) hd hpos)
  letI := occurrences_nonempty (rowWeight rows) hd hpos
  rw [literal_value]
  exact ceiling_value_gap _ _ hd hpos hp hgap

end HaltingLCS.WeightedRowCopy
