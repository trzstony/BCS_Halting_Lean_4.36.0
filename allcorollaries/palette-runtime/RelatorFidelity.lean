import NativeRelatorSyntax

/-! The native prefix syntax is serialization of the old relator AST, with the
original row order. In particular, the distinguished polynomial belongs to
the same numbered tile set as the forbidden-pair checks. -/

namespace HaltingLCS.RelatorFidelity

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativePaletteEncoding HaltingLCS.NativeRelatorSyntax
open HaltingLCS.DesignatedCorner

def atTile (T : Wang.TileSet) (mark : Finset (Fin T.length)) (i : Fin T.length) : TileRow :=
  ((T.get i).toTuple, decide (i ∈ mark))

def pack (T : Wang.TileSet) (mark : Finset (Fin T.length)) : List TileRow :=
  (List.finRange T.length).map (atTile T mark)

theorem zip_pack (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    (pack T mark).zipIdx = (List.finRange T.length).map fun i => (atTile T mark i, i.val) := by
  apply List.ext_getElem (by simp [pack])
  intro j hj hj'
  simp only [pack, List.getElem_zipIdx, Nat.zero_add, List.getElem_map, List.getElem_finRange, Fin.val_cast]

private theorem two_indices : List.finRange 2 = [0, 1] := by decide

private theorem qsum_eq (T : Wang.TileSet) :
    sum ((List.finRange T.length).map fun i => genQ i.val) =
      expr (RelatorExpr.sum ((List.finRange T.length).map fun i => RelatorExpr.var (.q i))) := by
  rw [expr_sum, List.map_map]
  rfl

private theorem expr_one {n : ℕ} : expr (1 : RelatorExpr (TilingGenerator n)) = one := rfl
private theorem expr_zero {n : ℕ} : expr (0 : RelatorExpr (TilingGenerator n)) = zero := rfl
private theorem expr_mul {n : ℕ} (r s : RelatorExpr (TilingGenerator n)) :
    expr (r * s) = mul (expr r) (expr s) := rfl
private theorem expr_sub {n : ℕ} (r s : RelatorExpr (TilingGenerator n)) :
    expr (r - s) = sub (expr r) (expr s) := rfl
private theorem expr_var {n : ℕ} (g : TilingGenerator n) :
    expr (RelatorExpr.var g) = var (genCode g) := rfl
private theorem expr_ite {n : ℕ} (p : Prop) [Decidable p] (a b : RelatorExpr (TilingGenerator n)) :
    expr (if p then a else b) = if p then expr a else expr b := apply_ite expr _ _ _

private theorem pairBlock_agree (T : Wang.TileSet) (mark : Finset (Fin T.length))
    (a b : Fin T.length) :
    pairBlock (atTile T mark a, a.val) (atTile T mark b, b.val) =
      let e := RelatorExpr.var (.e : TilingGenerator T.length)
      let q := fun i => RelatorExpr.var (.q i : TilingGenerator T.length)
      let u := fun i => RelatorExpr.var (.u i : TilingGenerator T.length)
      let t := fun j k => RelatorExpr.var (.t j k : TilingGenerator T.length)
      let conj := fun j x => t j false * x * t j true
      ([q a*q b-(if a = b then q a else 0), q a*u b-u b*q a] ++
       (if Wang.WangTile.HMatches (T.get a) (T.get b) then [] else [e*q a*(e*conj 0 (q b))]) ++
       (if Wang.WangTile.VMatches (T.get a) (T.get b) then [] else [e*q a*(e*conj 1 (q b))])).map expr := by
  simp only [pairBlock, atTile, Wang.WangTile.toTuple, Wang.WangTile.HMatches,
    Wang.WangTile.VMatches, Fin.val_inj, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, apply_ite (List.map expr), expr_mul, expr_sub, expr_var,
    expr_ite, expr_zero, genCode, genQ, genU, genE, genT, NativeRelatorSyntax.comm,
    forbid, conj, Fin.val_zero, Fin.val_one]
  by_cases hij : a = b <;> by_cases he : T[a.val].e = T[b.val].w <;>
    by_cases hv : T[a.val].n = T[b.val].s <;> simp [List.get_eq_getElem, hij, he, hv]

theorem relators_agree (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    relators (pack T mark) = (tilingRelators T).map expr := by
  simp only [relators, zip_pack, List.map_map, List.flatMap_map, Function.comp_def]
  rw [qsum_eq]
  simp only [tilingRelators, two_indices, directions, flags, List.map_append, List.map_cons,
    List.map_nil, List.map_flatMap, List.map_map, Function.comp_def,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.cons_append, List.append_assoc, Fin.val_zero, Fin.val_one,
    base, dirFixed, tileFixed, conj, NativeRelatorSyntax.comm, complement,
    expr_one, expr_mul, expr_sub, expr_var, genCode, genE, genV, genS, genT, genQ, genU,
    pairBlock_agree, expr_ite]

theorem mark_agree (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    markExpr (pack T mark) = expr (markExpression mark) := by
  rw [markExpr, zip_pack, markExpression, expr_sum, List.filter_map, List.map_map, List.map_map]
  rfl

theorem emit_agree (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    emit (pack T mark) = ((tilingRelators T).map expr, expr (markExpression mark)) :=
  Prod.ext (relators_agree T mark) (mark_agree T mark)

end HaltingLCS.RelatorFidelity

#print axioms HaltingLCS.RelatorFidelity.emit_agree
