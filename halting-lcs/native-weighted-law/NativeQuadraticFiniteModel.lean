import NativeQuadraticSyntax
import DesignatedCorner

/-! The actual ordered quadratic syntax has a finite marked algebra model
exactly for the same designated-periodic tiles as the earlier compiler.
This is a finite-model equivalence, not yet a soundness proof for the game. -/
namespace HaltingLCS.NativeQuadratic
open Papers.LowTotalDegree.BCSHalting HaltingLCS.DesignatedCorner Finset

def nativeOldName {n : ℕ} : TilingGenerator n → Tiles.Letter (Fin n)
  | .e => .e
  | .v => .v
  | .u i => .u i
  | .q i => .q i
  | .s j false => .s (decide (j = 1))
  | .s j true => .si (decide (j = 1))
  | .t j false => .t (decide (j = 1))
  | .t j true => .ti (decide (j = 1))

@[simp] theorem nativeName_nativeOldName {n : ℕ} (g : TilingGenerator n) :
    nativeName (nativeOldName g) = g := by
  cases g with
  | s j a => fin_cases j <;> cases a <;> rfl
  | t j a => fin_cases j <;> cases a <;> rfl
  | _ => rfl

@[simp] theorem nativeOldName_nativeName {n : ℕ} (g : Tiles.Letter (Fin n)) :
    nativeOldName (nativeName g) = g := by
  cases g with
  | s j => cases j <;> rfl
  | si j => cases j <;> rfl
  | t j => cases j <;> rfl
  | ti j => cases j <;> rfl
  | _ => rfl

def marksList {n : ℕ} (mark : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i ∈ mark))

theorem eval_markerExpr {n : ℕ} {R : Type} [Ring R]
    (x : Letter (Fin n) → R) (mark : Finset (Fin n)) :
    RelatorExpr.eval x (markerExpr (marksList mark)) = distinguished x mark := by
  rw [markerExpr, RelatorExpr.eval_sum, List.map_map]
  change ((marksList mark).map (fun i => x (.p i))).sum = _
  have hnd : (marksList mark).Nodup := (List.nodup_finRange _).filter _
  have hs : (marksList mark).toFinset = mark := by
    ext i
    simp [marksList]
  calc
    _ = ∑ i ∈ (marksList mark).toFinset, x (.p i) := (List.sum_toFinset _ hnd).symm
    _ = _ := by rw [hs]; rfl

theorem eval_marker_toList {n : ℕ} {R : Type} [Ring R]
    (x : Letter (Fin n) → R) (mark : Finset (Fin n)) :
    RelatorExpr.eval x (markerExpr mark.toList) = distinguished x mark := by
  classical
  rw [markerExpr, RelatorExpr.eval_sum, List.map_map]
  change (mark.toList.map (fun i => x (.p i))).sum = _
  calc
    _ = ∑ i ∈ mark.toList.toFinset, x (.p i) := (List.sum_toFinset _ mark.nodup_toList).symm
    _ = _ := by simp [distinguished]

theorem marker_wordEval_agrees {n : ℕ} (mark : Finset (Fin n)) :
    HaltingLCS.DetectingSupport.wordEval (markerExpr (marksList mark)) =
      HaltingLCS.DetectingSupport.wordEval (markerExpr mark.toList) := by
  unfold HaltingLCS.DetectingSupport.wordEval
  rw [eval_markerExpr,eval_marker_toList]

theorem finite_model (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    HasDesignatedPeriodicTiling T mark ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (φ : FreeAlgebra (ZMod 2) (Letter (Fin T.length)) →ₐ[ZMod 2] R),
        φ (markerExpr mark.toList).polynomial ≠ 0 ∧
        ∀ p ∈ relators T, φ p.polynomial = 0 := by
  rw [designated_periodic_iff_finite_relator_model T mark]
  constructor
  · rintro ⟨R,hR,hA,hF,φ,hm,hr⟩
    let f := fun g => φ (FreeAlgebra.ι (ZMod 2) g)
    have hLift : FreeAlgebra.lift (ZMod 2) f = φ := by
      ext x
      exact FreeAlgebra.lift_ι_apply f x
    have hrel : ∀ p ∈ tilingRelators T, RelatorExpr.eval f p = 0 := by
      intro p hp
      rw [← RelatorExpr.lift_polynomial,hLift]
      exact hr p hp
    obtain ⟨y,⟨hy,hq,hm'⟩,_⟩ := (native_unique_extension f).mp hrel
    refine ⟨R,hR,hA,hF,FreeAlgebra.lift (ZMod 2) y,?_ ,?_⟩
    · rw [RelatorExpr.lift_polynomial,eval_marker_toList,hm' mark]
      change (∑ i ∈ mark, f .e * f (.q i)) ≠ 0
      rw [← eval_markExpression f mark,← RelatorExpr.lift_polynomial,hLift]
      exact hm
    · intro p hp
      rw [RelatorExpr.lift_polynomial]
      exact (relators_vanish_iff y).mpr hq p hp
  · rintro ⟨R,hR,hA,hF,φ,hm,hr⟩
    let y := fun g => φ (FreeAlgebra.ι (ZMod 2) g)
    have hLift : FreeAlgebra.lift (ZMod 2) y = φ := by
      ext x
      exact FreeAlgebra.lift_ι_apply y x
    have hq : ∀ i, formula y (ban T) i = 0 := (relators_vanish_iff y).mp (by
      intro p hp
      rw [← RelatorExpr.lift_polynomial,hLift]
      exact hr p hp)
    let f : TilingGenerator T.length → R := restrict y ∘ nativeOldName
    have hy : restrict y = f ∘ nativeName := by funext g; simp [f]
    have hr' : ∀ p ∈ tilingRelators T, RelatorExpr.eval f p = 0 := by
      apply (native_vanish_iff f).mpr
      rw [← hy]
      exact old_relations y _ hq
    refine ⟨R,hR,hA,hF,FreeAlgebra.lift (ZMod 2) f,?_ ,?_⟩
    · rw [RelatorExpr.lift_polynomial,eval_markExpression]
      change Tiles.distinguished (f ∘ nativeName) mark ≠ 0
      rw [← hy,← marked_agrees y mark _ hq,← eval_marker_toList y mark,
        ← RelatorExpr.lift_polynomial,hLift]
      exact hm
    · intro p hp
      rw [RelatorExpr.lift_polynomial]
      exact hr' p hp

#print axioms marker_wordEval_agrees
#print axioms finite_model
end HaltingLCS.NativeQuadratic
