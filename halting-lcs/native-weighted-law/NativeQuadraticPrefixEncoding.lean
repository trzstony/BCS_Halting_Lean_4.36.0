import NativeQuadraticPrefix
import NativeQuadraticSyntax
import RelatorFidelity

set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-! Exact serialization of the new quadratic relation family on the packed
tile palette, followed by the actual bounded coefficient evaluator. -/
namespace HaltingLCS.NativeQuadraticDense
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeQuadratic HaltingLCS.NativeRelatorSyntax
def genCode {n : ℕ} : Letter (Fin n) → GeneratorCode
  | .old l => NativeRelatorSyntax.genCode (nativeName l)
  | .a j => (6,j.toNat,false)
  | .p i => (7,i.val,false)
  | .h i j => (8,i.val,j)

def encodeExpr {n : ℕ} : RelatorExpr (Letter (Fin n)) → Code
  | .one => one
  | .var g => var (genCode g)
  | .add r s => add (encodeExpr r) (encodeExpr s)
  | .sub r s => sub (encodeExpr r) (encodeExpr s)
  | .mul r s => mul (encodeExpr r) (encodeExpr s)

theorem encodeExpr_sum {n : ℕ} (r : List (RelatorExpr (Letter (Fin n)))) :
    encodeExpr (RelatorExpr.sum r) = NativeRelatorSyntax.sum (r.map encodeExpr) := by
  induction r with
  | nil => rfl
  | cons r rs ih =>
    change add (encodeExpr r) (encodeExpr (RelatorExpr.sum rs)) = _
    rw [ih]
    simp only [add, NativeRelatorSyntax.sum, List.map_cons, List.flatMap_cons,
      List.cons_append, List.append_assoc]


end HaltingLCS.NativeQuadraticDense

namespace HaltingLCS.NativeQuadraticPrefix
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeRelatorSyntax (Code Output var one zero mul sub add comm complement flags directions)
open HaltingLCS.NativeQuadratic
open HaltingLCS.NativeQuadraticDense (encodeExpr encodeExpr_sum)
open HaltingLCS.RelatorFidelity

private theorem expr_one {n : ℕ} : encodeExpr (1 : RelatorExpr (Letter (Fin n))) = one := rfl
private theorem expr_zero {n : ℕ} : encodeExpr (0 : RelatorExpr (Letter (Fin n))) = zero := rfl
private theorem expr_mul {n : ℕ} (r s : RelatorExpr (Letter (Fin n))) :
    encodeExpr (r * s) = mul (encodeExpr r) (encodeExpr s) := rfl
private theorem expr_sub {n : ℕ} (r s : RelatorExpr (Letter (Fin n))) :
    encodeExpr (r - s) = sub (encodeExpr r) (encodeExpr s) := rfl
private theorem expr_var {n : ℕ} (g : Letter (Fin n)) :
    encodeExpr (RelatorExpr.var g) = var (NativeQuadraticDense.genCode g) := rfl
private theorem expr_ite {n : ℕ} (p : Prop) [Decidable p] (a b : RelatorExpr (Letter (Fin n))) :
    encodeExpr (if p then a else b) = if p then encodeExpr a else encodeExpr b := apply_ite encodeExpr _ _ _

private theorem qsum_eq (T : Wang.TileSet) :
    NativeRelatorSyntax.sum ((List.finRange T.length).map fun i => NativeRelatorSyntax.genQ i.val) =
      encodeExpr (RelatorExpr.sum ((List.finRange T.length).map fun i =>
        RelatorExpr.var (.old (.q i) : Letter (Fin T.length)))) := by
  rw [encodeExpr_sum, List.map_map]
  rfl

private theorem pairBlock_agree (T : Wang.TileSet) (mark : Finset (Fin T.length))
    (a b : Fin T.length) :
    pairBlock (atTile T mark a, a.val) (atTile T mark b, b.val) =
      ([Tiles.Index.orth a b,.qu a b,.forbidden false a b,.forbidden true a b].map
        (fun i => encodeExpr (NativeQuadratic.expr T.length RelatorExpr.var (NativeQuadratic.ban T) (.inl i)))) := by
  simp only [pairBlock, atTile, Wang.WangTile.toTuple, NativeQuadratic.ban,
    Wang.WangTile.HMatches,Wang.WangTile.VMatches, Fin.val_inj, List.map_cons,
    List.map_nil,NativeQuadratic.expr,NativeQuadratic.restrict,Function.comp_apply,
    expr_mul,expr_sub,expr_var,expr_ite,expr_zero,NativeQuadraticDense.genCode,
    nativeName,NativeRelatorSyntax.genCode,NativeRelatorSyntax.genQ,NativeRelatorSyntax.genU,
    NativeRelatorSyntax.comm,genH]
  by_cases hij : a = b <;> by_cases he : T[a.val].e = T[b.val].w <;>
    by_cases hv : T[a.val].n = T[b.val].s <;> simp [List.get_eq_getElem,hij,he,hv,expr_ite,expr_zero,expr_mul,expr_var,NativeQuadraticDense.genCode,nativeName,NativeRelatorSyntax.genCode]

theorem relators_agree (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    relators (pack T mark) = (NativeQuadratic.relators T).map encodeExpr := by
  simp only [relators, zip_pack, List.map_map, List.flatMap_map, Function.comp_def]
  rw [qsum_eq]
  simp only [NativeQuadratic.relators,NativeQuadratic.indices, NativeQuadratic.oldIndices, NativeQuadratic.extraIndices, NativeQuadratic.dirIndices, NativeQuadratic.tileIndices, NativeQuadratic.extraDirIndices, NativeQuadratic.extraTileIndices,
    directions,flags, List.map_append,List.map_cons,List.map_nil,
    List.map_flatMap,List.map_map,Function.comp_def,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,
    List.cons_append,List.append_assoc, pairBlock_agree,
    base,dirFixed,tileFixed,rightBase,extraDir,extraTile,
    NativeQuadratic.expr,NativeQuadratic.restrict,
    expr_ite,expr_zero,expr_one,expr_mul,expr_sub,expr_var,NativeQuadraticDense.genCode,
    nativeName,dir,NativeRelatorSyntax.genCode,NativeRelatorSyntax.genE,
    NativeRelatorSyntax.genV,NativeRelatorSyntax.genS,NativeRelatorSyntax.genT,
    NativeRelatorSyntax.genQ,NativeRelatorSyntax.genU,NativeRelatorSyntax.comm,
    NativeRelatorSyntax.complement,genA,genP,genH,Bool.toNat,
    Fin.val_zero,Fin.val_one]
  <;> simp only [expr_ite, expr_zero, expr_mul, expr_var, NativeQuadraticDense.genCode, nativeName,
    NativeRelatorSyntax.genCode, NativeQuadratic.ban, Bool.false_eq_true, ite_false, ite_true,
    List.map_append, List.map_flatMap, List.map_map, List.flatMap_map, Function.comp_def]
  <;> rfl

theorem mark_agree (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    markExpr (pack T mark) = encodeExpr (markerExpr
      ((List.finRange T.length).filter (fun i => decide (i ∈ mark)))) := by
  rw [markExpr,zip_pack,markerExpr,encodeExpr_sum,List.filter_map,List.map_map,List.map_map]
  rfl

theorem emit_agree (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    emit (pack T mark) =
      ((NativeQuadratic.relators T).map encodeExpr,
      encodeExpr (markerExpr ((List.finRange T.length).filter (fun i => decide (i ∈ mark))))) :=
  Prod.ext (relators_agree T mark) (mark_agree T mark)


#print axioms emit_agree
end HaltingLCS.NativeQuadraticPrefix
