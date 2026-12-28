import NativeQuadraticTile

/-! Identification of indexed relations with the old native syntax.
No nonzero marker hypothesis is used: this concerns all ring assignments. -/
namespace HaltingLCS.NativeQuadratic
open Papers.LowTotalDegree.BCSHalting RelatorExpr

def dir (j : Bool) : Fin 2 := if j then 1 else 0

private theorem dir_surj : Function.Surjective dir := by
  intro j
  fin_cases j
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

def nativeName {n : ℕ} : Tiles.Letter (Fin n) → TilingGenerator n
  | .e => .e
  | .v => .v
  | .u i => .u i
  | .q i => .q i
  | .s j => .s (dir j) false
  | .si j => .s (dir j) true
  | .t j => .t (dir j) false
  | .ti j => .t (dir j) true

def ban (T : Wang.TileSet) (j : Bool) (i k : Fin T.length) : Prop :=
  if j then ¬ Wang.WangTile.VMatches (T.get i) (T.get k)
  else ¬ Wang.WangTile.HMatches (T.get i) (T.get k)

private theorem all_fin {n} (p : Fin n → Prop) :
    (∀ a ∈ List.finRange n, p a) ↔ ∀ a, p a :=
  ⟨fun h a => h a (List.mem_finRange a), fun h a _ => h a⟩

private theorem all_if_single {A : Type*} (p : A → Prop) (b : Prop)
    [Decidable b] (a : A) :
    (∀ x ∈ (if b then [] else [a]), p x) ↔ (¬ b → p a) := by
  by_cases h : b <;> simp [h]

private theorem sum_finRange {R : Type*} [AddCommMonoid R] {n} (f : Fin n → R) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih,
      Fin.sum_univ_succ]
    rfl

private theorem eval_cond {G : Type} {R : Type*} [Ring R] (f : G → R)
    (p : Prop) [Decidable p] (a : RelatorExpr G) :
    eval f (if p then a else 0) = if p then eval f a else 0 := by
  split <;> simp only [eval_zero, *]

/-- The indexed old relation family used by the quadratic extension has exactly
the same solutions as the previous explicit relator list. Zero placeholders
and duplicates do not change the solution locus. -/
theorem native_vanish_iff {T : Wang.TileSet} {R : Type} [Ring R]
    (f : TilingGenerator T.length → R) :
    (∀ p ∈ tilingRelators T, eval f p = 0) ↔
    ∀ i, Tiles.formula (f ∘ nativeName) (ban T) i = 0 := by
  simp only [tilingRelators, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, List.forall_mem_cons, all_fin, all_if_single,
    List.not_mem_nil, false_implies, implies_true, and_true, eval_sub, eval_cond,
    eval_sum, List.map_map, Function.comp_apply, eval, sum_finRange, sub_eq_zero]
  constructor
  · rintro ⟨⟨⟨hei, hv, hsc, htc, hqs⟩, hj⟩, hi⟩ i
    have hj₁ (j : Fin 2) := (hj j).1.1.1
    have hj₂ (j : Fin 2) := (hj j).1.1.2
    cases i with
    | ee => exact sub_eq_zero.mpr hei
    | vc => exact sub_eq_zero.mpr hv.symm
    | ss => exact sub_eq_zero.mpr hsc
    | tt => exact sub_eq_zero.mpr htc
    | total => exact sub_eq_zero.mpr hqs
    | sl j => exact sub_eq_zero.mpr (hj₁ (dir j)).1
    | sr j => exact sub_eq_zero.mpr (hj₁ (dir j)).2.1
    | tl j => exact sub_eq_zero.mpr (hj₁ (dir j)).2.2.1
    | tr j => exact sub_eq_zero.mpr (hj₁ (dir j)).2.2.2.1
    | te j => exact sub_eq_zero.mpr (hj₁ (dir j)).2.2.2.2.1
    | tv j => exact sub_eq_zero.mpr (hj₁ (dir j)).2.2.2.2.2
    | sc j => exact sub_eq_zero.mpr (hj₂ (dir j)).1.symm
    | sic j => exact sub_eq_zero.mpr (hj₂ (dir j)).2.symm
    | ts j k => exact sub_eq_zero.mpr (((hj (dir j)).1.2 (dir k)).1)
    | tsi j k => exact sub_eq_zero.mpr (((hj (dir j)).1.2 (dir k)).2)
    | tu j i => exact sub_eq_zero.mpr ((hj (dir j)).2 i)
    | uc i => exact sub_eq_zero.mpr (hi i).1.1.1.symm
    | qe i => exact sub_eq_zero.mpr (hi i).1.1.2.1
    | qv i => exact sub_eq_zero.mpr (hi i).1.1.2.2.1
    | uv i => exact sub_eq_zero.mpr (hi i).1.1.2.2.2
    | qs i j => exact sub_eq_zero.mpr ((hi i).1.2 (dir j)).1
    | qsi i j => exact sub_eq_zero.mpr ((hi i).1.2 (dir j)).2
    | qu i k => exact sub_eq_zero.mpr ((hi i).2 k).1.1.2
    | qq i =>
      simpa [Tiles.formula, nativeName, Function.comp_apply,sub_eq_zero] using ((hi i).2 i).1.1.1
    | orth i k =>
      by_cases h : i = k
      · simp [Tiles.formula,h]
      · simpa [Tiles.formula, nativeName, Function.comp_apply, h] using ((hi i).2 k).1.1.1
    | forbidden j i k =>
      cases j
      · by_cases h : Wang.WangTile.HMatches (T.get i) (T.get k)
        · rw [Tiles.formula]
          have hb : ¬ ban T false i k := fun hbad => hbad h
          rw [ite_eq_right hb]
        · rw [Tiles.formula]
          have hb : ban T false i k := h
          rw [ite_eq_left hb]
          exact ((hi i).2 k).1.2 h
      · by_cases h : Wang.WangTile.VMatches (T.get i) (T.get k)
        · rw [Tiles.formula]
          have hb : ¬ ban T true i k := fun hbad => hbad h
          rw [ite_eq_right hb]
        · rw [Tiles.formula]
          have hb : ban T true i k := h
          rw [ite_eq_left hb]
          exact ((hi i).2 k).2 h
  · intro H
    -- Work with each defining equation as an equality, preserving its exact sign.
    have h (i : Tiles.Index (Fin T.length)) := H i
    refine ⟨⟨⟨sub_eq_zero.mp (h .ee), (sub_eq_zero.mp (h .vc)).symm,
      sub_eq_zero.mp (h .ss), sub_eq_zero.mp (h .tt),sub_eq_zero.mp (h .total)⟩, ?_⟩, ?_⟩
    · intro j
      obtain ⟨j,rfl⟩ := dir_surj j
      refine ⟨⟨⟨⟨sub_eq_zero.mp (h (.sl j)),sub_eq_zero.mp (h (.sr j)),
        sub_eq_zero.mp (h (.tl j)),sub_eq_zero.mp (h (.tr j)),
        sub_eq_zero.mp (h (.te j)),sub_eq_zero.mp (h (.tv j))⟩,
        (sub_eq_zero.mp (h (.sc j))).symm,(sub_eq_zero.mp (h (.sic j))).symm⟩, ?_⟩, ?_⟩
      · intro k
        obtain ⟨k,rfl⟩ := dir_surj k
        exact ⟨sub_eq_zero.mp (h (.ts j k)),sub_eq_zero.mp (h (.tsi j k))⟩
      · intro i
        exact sub_eq_zero.mp (h (.tu j i))
    · intro i
      refine ⟨⟨⟨(sub_eq_zero.mp (h (.uc i))).symm,sub_eq_zero.mp (h (.qe i)),
        sub_eq_zero.mp (h (.qv i)),sub_eq_zero.mp (h (.uv i))⟩,?_⟩,?_⟩
      · intro j
        obtain ⟨j,rfl⟩ := dir_surj j
        exact ⟨sub_eq_zero.mp (h (.qs i j)),sub_eq_zero.mp (h (.qsi i j))⟩
      · intro k
        refine ⟨⟨⟨?_,sub_eq_zero.mp (h (.qu i k))⟩,?_⟩,?_⟩
        · by_cases e : i = k
          · subst k
            simpa [Tiles.formula,nativeName,Function.comp_apply,sub_eq_zero] using h (.qq i)
          · simpa [Tiles.formula,nativeName,Function.comp_apply,e] using h (.orth i k)
        · intro hh
          have H := h (.forbidden false i k)
          rw [Tiles.formula] at H
          have hb : ban T false i k := hh
          rw [ite_eq_left hb] at H
          exact H
        · intro hv
          have H := h (.forbidden true i k)
          rw [Tiles.formula] at H
          have hb : ban T true i k := hv
          rw [ite_eq_left hb] at H
          exact H

theorem native_unique_extension {T : Wang.TileSet} {R : Type} [Ring R]
    (f : TilingGenerator T.length → R) :
    (∀ p ∈ tilingRelators T, eval f p = 0) ↔
    ∃! y : Letter (Fin T.length) → R, restrict y = f ∘ nativeName ∧
      (∀ i, formula y (ban T) i = 0) ∧
      ∀ mark, distinguished y mark = Tiles.distinguished (f ∘ nativeName) mark :=
  (native_vanish_iff f).trans (unique_extension _ _)

#print axioms native_unique_extension
end HaltingLCS.NativeQuadratic
