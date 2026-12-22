module

public import Papers.LowTotalDegree.BCSHalting.PrecisionProgramConstructors
public import Papers.LowTotalDegree.BCSHalting.PrimitiveWangPatches
import Mathlib.Tactic

/-! Natural-code programs for the original four compressed relations.
The programs retain the original syntactic gate values and ordering. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveTilingPrograms

open PrecisionCircuitPrograms PrecisionProgramConstructors
open FourRelatorCompiler (Generator generatorCode exponent size padded)
open scoped BigOperators

def packVar (g : ℕ) : Code := mul (mul pivotCode z) (unitCode g 0)

def e : Code := packVar 0
def v : Code := packVar 1
def b : Code := sub pivotCode e
def s (j : ℕ) (a : Bool) : Code := packVar (2 + 2 * j + a.toNat)
def t (j : ℕ) (a : Bool) : Code := packVar (6 + 2 * j + a.toNat)
def u (i : ℕ) : Code := packVar (10 + i)
def q (m i : ℕ) : Code := packVar (10 + m + i)

def zeroInCorner : Code := sub pivotCode pivotCode
def conj (j : ℕ) (p : Code) : Code := mul (mul (t j false) p) (t j true)
def comm (p r : Code) : Code := sub (mul p r) (mul r p)

def tilesD (T : Wang.TileSet) (i : ℕ) : Wang.WangTile := T.getD i ⟨0, 0, 0, 0⟩

def codeTilingRelators (T : Wang.TileSet) : List Code :=
  let jx := List.range 2
  let ix := List.range T.length
  let ax := [false, true]
  let q := q T.length
  [sub (mul e e) e, sub (mul (mul b v) e) v, comm (s 0 false) (s 1 false),
    comm (t 0 false) (t 1 false), sub (sum zeroInCorner (ix.map q)) pivotCode] ++
  (jx.flatMap fun j =>
    [sub (mul (s j true) (s j false)) b, sub (mul (s j false) (s j true)) b,
      sub (mul (t j true) (t j false)) pivotCode, sub (mul (t j false) (t j true)) pivotCode,
      sub (conj j e) e, sub (conj j v) (mul (s j false) v)] ++
    (ax.map fun a => sub (mul (mul b (s j a)) b) (s j a)) ++
    (jx.flatMap fun k => ax.map fun a => sub (conj j (s k a)) (s k a)) ++
    (ix.map fun i => sub (conj j (u i)) (u i))) ++
  (ix.flatMap fun i =>
    [sub (mul (mul e (u i)) b) (u i), comm (q i) e, comm (q i) v,
      sub (mul e (q i)) (mul (u i) v)] ++
    (jx.flatMap fun j => ax.map fun a => comm (q i) (s j a)) ++
    (ix.flatMap fun k =>
      [sub (mul (q i) (q k)) (if i = k then q i else zeroInCorner), comm (q i) (u k)] ++
      (if Wang.WangTile.HMatches (tilesD T i) (tilesD T k) then []
        else [mul (mul e (q i)) (mul e (conj 0 (q k)))]) ++
      (if Wang.WangTile.VMatches (tilesD T i) (tilesD T k) then []
        else [mul (mul e (q i)) (mul e (conj 1 (q k)))])))

def codeSize (T : Wang.TileSet) : ℕ := max 2 (max (10 + 2 * T.length) (codeTilingRelators T).length)

def equationPrograms (T : Wang.TileSet) : List Code :=
  let n := codeSize T - 1
  [pow x (n + 1), pow y (n + 1),
    sub (add (mul x y) (mul (pow y n) (pow x n))) one,
    sum zero ((List.range (n + 1)).map fun j =>
      mul (unitCode j 0) ((codeTilingRelators T).getD j zeroInCorner))]

private theorem finRange_values (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.range_succ_eq_map, ← ih, List.map_map]
    rfl

private theorem getD_exact (T : Wang.TileSet) (i : Fin T.length) : tilesD T i = T.get i := by
  rw [tilesD, List.getD_eq_getElem _ _ i.isLt]
  rfl

theorem codeTilingRelators_exact (T : Wang.TileSet) :
    codeTilingRelators T = (tilingRelators T).map
      (emit pivotCode (fun g => packVar (generatorCode g))) := by
  simp only [codeTilingRelators, tilingRelators, ← finRange_values,
    List.map_append, List.map_flatMap, List.map_map, List.flatMap_map, List.map_cons,
    List.map_nil, Function.comp_def,
    emit_one, emit_sub, emit_mul, emit_sum, apply_ite]
  simp only [emit, generatorCode, e, v, b, u, q, s, t, comm, conj,
    zeroInCorner, getD_exact]
  -- The subtype equality in the orthogonality clauses is value equality.
  simp only [Fin.ext_iff]
  rfl

theorem codeSize_exact (T : Wang.TileSet) : codeSize T = size T := by
  rw [codeSize, codeTilingRelators_exact, List.length_map, size]

theorem equationPrograms_exact (T : Wang.TileSet) :
    equationPrograms T = (List.ofFn (FourRelatorCompiler.equations T)).map program := by
  rw [equationPrograms, codeSize_exact]
  simp only [FourRelatorCompiler.equations, List.ofFn_succ, List.ofFn_zero, List.map_cons,
    List.map_nil, Matrix.cons_val_zero, Matrix.cons_val_succ, exponent, program_pow,
    program_add, program_mul, program_sub, program_one]
  have hx : program FourRelatorCompiler.X = x := rfl
  have hy : program FourRelatorCompiler.Y = y := rfl
  have hz : program FourRelatorCompiler.Z = z := rfl
  rw [hx, hy]
  congr 2
  unfold FourRelatorCompiler.payload
  simp only [program_sum, program_mul, program_subst, program_pivot, program_unit,
    FourRelatorCompiler.padded, FourRelatorCompiler.index, codeTilingRelators_exact, hz,
    List.map_map, Function.comp_def, ← finRange_values, packVar]
  let f : RelatorExpr (TilingGenerator T.length) → Code :=
    emit pivotCode (fun g => mul (mul pivotCode z) (unitCode (generatorCode g) 0))
  have hGet (j : ℕ) : ((tilingRelators T).map f).getD j zeroInCorner =
      f ((tilingRelators T).getD j 0) := List.getD_map (tilingRelators T) 0 f
  simp only [f] at hGet
  simp only [hGet]
  rfl

section Recursion

open Primrec

private theorem packVar_rec : Primrec packVar :=
  mul_rec.comp (const (mul pivotCode z)) (unitCode_rec.comp .id (const 0))

private theorem st_rec (a : ℕ) : Primrec₂ fun j (b : Bool) => packVar (a + 2 * j + b.toNat) :=
  packVar_rec.comp (nat_add.comp
    (nat_add.comp (const a) (nat_mul.comp (const 2) fst))
    ((dom_bool Bool.toNat).comp snd))

private theorem s_rec : Primrec₂ s := st_rec 2
private theorem t_rec : Primrec₂ t := st_rec 6
private theorem u_rec : Primrec u := packVar_rec.comp (nat_add.comp (const 10) .id)
private theorem q_rec : Primrec₂ q :=
  packVar_rec.comp (nat_add.comp (nat_add.comp (const 10) fst) snd)

private theorem conj_rec : Primrec₂ conj :=
  mul_rec.comp (mul_rec.comp (t_rec.comp fst (const false)) snd)
    (t_rec.comp fst (const true))

private theorem comm_rec : Primrec₂ comm :=
  sub_rec.comp (mul_rec.comp fst snd) (mul_rec.comp snd fst)

private theorem tile_get_rec : Primrec₂ tilesD := list_getD _

private theorem tileH_rec : PrimrecRel Wang.WangTile.HMatches := by
  have he : Primrec fun t : Wang.WangTile => t.e :=
    fst.comp (snd.comp (snd.comp (of_equiv (e := PrimitiveWangPatches.codeEquiv))))
  have hw : Primrec fun t : Wang.WangTile => t.w :=
    snd.comp (snd.comp (snd.comp (of_equiv (e := PrimitiveWangPatches.codeEquiv))))
  exact Primrec.eq.comp (he.comp fst) (hw.comp snd)

private theorem tileV_rec : PrimrecRel Wang.WangTile.VMatches := by
  have hn : Primrec fun t : Wang.WangTile => t.n :=
    fst.comp (of_equiv (e := PrimitiveWangPatches.codeEquiv))
  have hs : Primrec fun t : Wang.WangTile => t.s :=
    fst.comp (snd.comp (of_equiv (e := PrimitiveWangPatches.codeEquiv)))
  exact Primrec.eq.comp (hn.comp fst) (hs.comp snd)

private theorem mapU {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A → List B} {g : A × B → C} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).map fun b => g (a,b) := list_map hf hg.to₂

private theorem tileIndices_rec : Primrec fun T : Wang.TileSet => List.range T.length :=
  list_range.comp list_length

set_option maxHeartbeats 1200000 in
-- Instantiating the nested finite tile loops creates several list-recursion goals.
theorem codeTilingRelators_rec : Primrec codeTilingRelators := by
  have hQ : Primrec fun T : Wang.TileSet => (List.range T.length).map (q T.length) :=
    list_map tileIndices_rec (q_rec.comp (list_length.comp fst) snd).to₂
  let Q := Wang.TileSet × ℕ
  let R := Q × ℕ
  let inside (a : R) :=
    let T := a.1.1
    let i := a.1.2
    let k := a.2
    let q := q T.length
    sub (mul (q i) (q k)) (if i = k then q i else zeroInCorner) ::
      comm (q i) (u k) ::
        ((if Wang.WangTile.HMatches (tilesD T i) (tilesD T k) then []
          else [mul (mul e (q i)) (mul e (conj 0 (q k)))]) ++
         (if Wang.WangTile.VMatches (tilesD T i) (tilesD T k) then []
          else [mul (mul e (q i)) (mul e (conj 1 (q k)))]))
  have hI : Primrec fun z : R => z.1.2 := snd.comp fst
  have hK : Primrec fun z : R => z.2 := snd
  have hT : Primrec fun z : R => z.1.1 := fst.comp fst
  have hQI := q_rec.comp (list_length.comp hT) hI
  have hQK := q_rec.comp (list_length.comp hT) hK
  have hTest₁ := tileH_rec.comp (tile_get_rec.comp hT hI) (tile_get_rec.comp hT hK)
  have hTest₂ := tileV_rec.comp (tile_get_rec.comp hT hI) (tile_get_rec.comp hT hK)
  have hPairLeft := Primrec.ite (Primrec.eq.comp hI hK) hQI (const zeroInCorner)
  have hExtra (j : ℕ) (P : R → Prop) [DecidablePred P] (hP : PrimrecPred P) :
      Primrec fun z : R => if P z then [] else
        [mul (mul e (q z.1.1.length z.1.2)) (mul e (conj j (q z.1.1.length z.2)))] :=
    Primrec.ite hP (const []) (list_cons.comp
      (mul_rec.comp (mul_rec.comp (const e) hQI)
        (mul_rec.comp (const e) (conj_rec.comp (const j) hQK))) (const []))
  have hInside : Primrec inside :=
    list_cons.comp (sub_rec.comp (mul_rec.comp hQI hQK) hPairLeft)
      (list_cons.comp (comm_rec.comp hQI (u_rec.comp hK))
        (list_append.comp (hExtra 0 _ hTest₁) (hExtra 1 _ hTest₂)))
  have hInsideMap : Primrec fun a : Q =>
      (List.range a.1.length).flatMap fun k => inside (a, k) :=
    list_flatMap (tileIndices_rec.comp fst) hInside.to₂
  let sPiece (z : R × Bool) := comm (q z.1.1.1.length z.1.1.2) (s z.1.2 z.2)
  have hS : Primrec sPiece :=
    comm_rec.comp
      (q_rec.comp (list_length.comp (fst.comp (fst.comp fst)))
        (snd.comp (fst.comp fst))) (s_rec.comp (snd.comp fst) snd)
  have hSs : Primrec fun z : R => [false, true].map fun b => sPiece (z, b) :=
    list_map (const _) hS.to₂
  have hSMap : Primrec fun z : Q =>
      (List.range 2).flatMap fun j => [false, true].map fun b => sPiece ((z, j), b) :=
    list_flatMap (const _) hSs.to₂
  let tilePart (a : Q) :=
    let q := q a.1.length a.2
    [sub (mul (mul e (u a.2)) b) (u a.2), comm q e, comm q v,
      sub (mul e q) (mul (u a.2) v)] ++
    ((List.range 2).flatMap fun j => [false, true].map fun b => sPiece ((a, j), b)) ++
    ((List.range a.1.length).flatMap fun k => inside (a, k))
  have hTilePart : Primrec tilePart := by
    have hUa : Primrec fun a : Q => u a.2 := u_rec.comp snd
    have hQa : Primrec fun a : Q => q a.1.length a.2 := q_rec.comp (list_length.comp fst) snd
    have hEa := mul_rec.comp (const e) hQa
    have hc := list_cons.comp (sub_rec.comp (mul_rec.comp (mul_rec.comp
      (const e) hUa) (const b)) hUa) <| list_cons.comp (comm_rec.comp hQa (const e)) <|
      list_cons.comp (comm_rec.comp hQa (const v)) <|
      list_cons.comp (sub_rec.comp hEa (mul_rec.comp hUa (const v))) (const [])
    exact list_append.comp (list_append.comp hc hSMap) hInsideMap
  have hTileMap : Primrec fun T : Wang.TileSet =>
      (List.range T.length).flatMap fun i => tilePart (T, i) :=
    list_flatMap tileIndices_rec hTilePart.to₂
  let A := Wang.TileSet × ℕ
  let axPart (a : A) :=
    let j := a.2
    [sub (mul (s j true) (s j false)) b, sub (mul (s j false) (s j true)) b,
      sub (mul (t j true) (t j false)) pivotCode, sub (mul (t j false) (t j true)) pivotCode,
      sub (conj j e) e, sub (conj j v) (mul (s j false) v)] ++
    ([false, true].map fun a => sub (mul (mul b (s j a)) b) (s j a)) ++
    ((List.range 2).flatMap fun k => [false, true].map fun a => sub (conj j (s k a)) (s k a)) ++
    ((List.range a.1.length).map fun i => sub (conj j (u i)) (u i))
  have haxA (g : Bool) : Primrec fun z : A => s z.2 g := s_rec.comp snd (const g)
  have haxT (g : Bool) : Primrec fun z : A => t z.2 g := t_rec.comp snd (const g)
  have hax₁ : Primrec fun z : A =>
      [false, true].map fun x => sub (mul (mul b (s z.2 x)) b) (s z.2 x) := by
    have hs : Primrec fun z : A × Bool => s z.1.2 z.2 := s_rec.comp (snd.comp fst) snd
    exact list_map (const _)
      (sub_rec.comp (mul_rec.comp (mul_rec.comp (const b) hs) (const b)) hs).to₂
  have hax₂ : Primrec fun z : A =>
      (List.range 2).flatMap fun k => [false, true].map fun g =>
        sub (conj z.2 (s k g)) (s k g) := by
    have hs : Primrec fun z : (A × ℕ) × Bool => s z.1.2 z.2 := s_rec.comp (snd.comp fst) snd
    exact list_flatMap (const _) (list_map (const _) <|
      (sub_rec.comp (conj_rec.comp (snd.comp (fst.comp fst)) hs) hs).to₂).to₂
  have hax₃ : Primrec fun z : A =>
      (List.range z.1.length).map fun i => sub (conj z.2 (u i)) (u i) :=
    list_map (tileIndices_rec.comp fst)
      (sub_rec.comp (conj_rec.comp (snd.comp fst) (u_rec.comp snd)) (u_rec.comp snd)).to₂
  have hAxPart : Primrec axPart := by
    have hm (g : Bool) := sub_rec.comp (mul_rec.comp (haxA g) (haxA (!g))) (const b)
    have ht (g : Bool) :=
      sub_rec.comp (mul_rec.comp (haxT g) (haxT (!g))) (const pivotCode)
    have hc := list_cons.comp (hm true) <| list_cons.comp (hm false) <|
      list_cons.comp (ht true) <| list_cons.comp (ht false) <|
      list_cons.comp (sub_rec.comp (conj_rec.comp snd (const e)) (const e)) <|
      list_cons.comp (sub_rec.comp (conj_rec.comp snd (const v))
        (mul_rec.comp (haxA false) (const v))) (const [])
    exact list_append.comp (list_append.comp (list_append.comp hc hax₁) hax₂) hax₃
  have hAxis : Primrec fun T : Wang.TileSet => (List.range 2).flatMap fun j => axPart (T, j) :=
    list_flatMap (const _) hAxPart.to₂
  have hMain : Primrec fun T : Wang.TileSet =>
      [sub (mul e e) e, sub (mul (mul b v) e) v, comm (s 0 false) (s 1 false),
        comm (t 0 false) (t 1 false), sub (sum zeroInCorner ((List.range T.length).map
          (q T.length))) pivotCode] :=
    list_cons.comp (const _) <| list_cons.comp (const _) <| list_cons.comp (const _) <|
      list_cons.comp (const _) <| list_cons.comp (sub_rec.comp
        (sum_rec.comp (const _) hQ) (const _)) (const [])
  exact list_append.comp (list_append.comp hMain hAxis) hTileMap

theorem codeSize_rec : Primrec codeSize := by
  unfold codeSize
  exact nat_max.comp (const 2) (nat_max.comp
    (nat_add.comp (const 10) (nat_mul.comp (const 2) list_length))
    (list_length.comp codeTilingRelators_rec))

theorem equationPrograms_rec : Primrec equationPrograms := by
  have hs : Primrec fun T => codeSize T - 1 := nat_sub.comp codeSize_rec (const 1)
  have hget : Primrec₂ fun T j => (codeTilingRelators T).getD j zeroInCorner :=
    (list_getD _).comp (codeTilingRelators_rec.comp fst) snd
  have hList : Primrec fun T =>
      (List.range ((codeSize T - 1) + 1)).map fun j =>
        mul (unitCode j 0) ((codeTilingRelators T).getD j zeroInCorner) :=
    mapU (list_range.comp (nat_add.comp hs (const 1)))
      (mul_rec.comp (unitCode_rec.comp snd (const 0)) hget)
  unfold equationPrograms
  dsimp only
  have hpX := pow_rec.comp (const x) (nat_add.comp hs (const 1))
  have hpY := pow_rec.comp (const y) (nat_add.comp hs (const 1))
  have hpXY := sub_rec.comp
    (add_rec.comp (const (mul x y))
      (mul_rec.comp (pow_rec.comp (const y) hs) (pow_rec.comp (const x) hs)))
    (const one)
  exact list_cons.comp hpX <| list_cons.comp hpY <| list_cons.comp hpXY <|
    list_cons.comp (sum_rec.comp (const zero) hList) (const [])

end Recursion

end Papers.LowTotalDegree.BCSHalting.PrimitiveTilingPrograms
