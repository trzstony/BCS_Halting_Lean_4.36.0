import PaletteEncoding

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-! Framed prefix syntax for the literal uncompressed tile relators. -/

namespace HaltingLCS.NativeRelatorSyntax

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativePaletteEncoding
open Turing.MultiTapeTM ComputableInPolyTime

abbrev GeneratorCode := ℕ × ℕ × Bool
abbrev Token := ℕ × GeneratorCode
abbrev Code := List Token
abbrev Output := List Code × Code
abbrev IndexedTile := TileRow × ℕ

def encGen : GeneratorCode ↪ List Bool := encPair encNat (encPair encNat encBool)
def encToken : Token ↪ List Bool := encPair encNat encGen
def encCode : Code ↪ List Bool := encList encToken
def encOutput : Output ↪ List Bool := encPair (encList encCode) encCode
def encIndexed : IndexedTile ↪ List Bool := encPair encTileRow encUnary

def tok (op : ℕ) : Token := (op, 0, 0, false)
def var (g : GeneratorCode) : Code := [(1, g)]
def one : Code := [tok 0]
def add (r s : Code) : Code := tok 2 :: (r ++ s)
def sub (r s : Code) : Code := tok 3 :: (r ++ s)
def mul (r s : Code) : Code := tok 4 :: (r ++ s)
def zero : Code := sub one one
def genE : Code := var (0, 0, false)
def genV : Code := var (1, 0, false)
def genS (j : ℕ) (a : Bool) : Code := var (2, j, a)
def genT (j : ℕ) (a : Bool) : Code := var (3, j, a)
def genU (i : ℕ) : Code := var (4, i, false)
def genQ (i : ℕ) : Code := var (5, i, false)

def genCode {n : ℕ} : TilingGenerator n → GeneratorCode
  | .e => (0, 0, false)
  | .v => (1, 0, false)
  | .s j a => (2, j.val, a)
  | .t j a => (3, j.val, a)
  | .u i => (4, i.val, false)
  | .q i => (5, i.val, false)

def expr {n : ℕ} : RelatorExpr (TilingGenerator n) → Code
  | .one => one
  | .var g => var (genCode g)
  | .add r s => add (expr r) (expr s)
  | .sub r s => sub (expr r) (expr s)
  | .mul r s => mul (expr r) (expr s)

def sum (rs : List Code) : Code :=
  (rs.flatMap fun c => tok 2 :: c) ++ zero

theorem expr_sum {n : ℕ} (r : List (RelatorExpr (TilingGenerator n))) :
    expr (RelatorExpr.sum r) = sum (r.map expr) := by
  induction r with
  | nil => rfl
  | cons r rs ih =>
    change add (expr r) (expr (RelatorExpr.sum rs)) = _
    rw [ih]
    simp only [add, sum, List.map_cons, List.flatMap_cons, List.cons_append, List.append_assoc]

section RuntimeKernels

variable {X : Type} {enc : X ↪ List Bool}

@[fun_prop] theorem codeVar {g : X → GeneratorCode} (hg : ComputableInPolyTime g enc encGen) :
    ComputableInPolyTime (fun x => var (g x)) enc encCode :=
  ((const 1).prod hg).cons' (const [])

@[fun_prop] theorem codeAdd {r s : X → Code}
    (hr : ComputableInPolyTime r enc encCode) (hs : ComputableInPolyTime s enc encCode) :
    ComputableInPolyTime (fun x => add (r x) (s x)) enc encCode :=
  (const (tok 2)).cons' (listAppend' hr hs)

@[fun_prop] theorem codeSub {r s : X → Code}
    (hr : ComputableInPolyTime r enc encCode) (hs : ComputableInPolyTime s enc encCode) :
    ComputableInPolyTime (fun x => sub (r x) (s x)) enc encCode :=
  (const (tok 3)).cons' (listAppend' hr hs)

@[fun_prop] theorem codeMul {r s : X → Code}
    (hr : ComputableInPolyTime r enc encCode) (hs : ComputableInPolyTime s enc encCode) :
    ComputableInPolyTime (fun x => mul (r x) (s x)) enc encCode :=
  (const (tok 4)).cons' (listAppend' hr hs)

@[fun_prop] theorem codeU {i : X → ℕ} (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => genU (i x)) enc encCode :=
  codeVar ((const 4).prod (hi.prod (const false)))

@[fun_prop] theorem codeQ {i : X → ℕ} (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => genQ (i x)) enc encCode :=
  codeVar ((const 5).prod (hi.prod (const false)))

theorem codeSum : ComputableInPolyTime sum (encList encCode) encCode := by
  exact listAppend' (flatMapWithInput id' ((const (tok 2)).cons' (snd _ _))) (const zero)

theorem number_polytime :
    ComputableInPolyTime (fun tiles : List TileRow => tiles.zipIdx) (encList encTileRow)
      (encList encIndexed) := zipIdx encTileRow

end RuntimeKernels

def comm (a c : Code) : Code := sub (mul a c) (mul c a)
def conj (j : ℕ) (a : Code) : Code := mul (mul (genT j false) a) (genT j true)
def complement : Code := sub one genE
def base : List Code :=
  [sub (mul genE genE) genE, sub (mul (mul complement genV) genE) genV,
    comm (genS 0 false) (genS 1 false), comm (genT 0 false) (genT 1 false)]
def directions : List ℕ := [0, 1]
def flags : List Bool := [false, true]

def dirFixed (j : ℕ) : List Code :=
  [sub (mul (genS j true) (genS j false)) complement,
    sub (mul (genS j false) (genS j true)) complement,
    sub (mul (genT j true) (genT j false)) one,
    sub (mul (genT j false) (genT j true)) one,
    sub (conj j genE) genE, sub (conj j genV) (mul (genS j false) genV)] ++
  flags.map (fun a => sub (mul (mul complement (genS j a)) complement) (genS j a)) ++
  (directions.flatMap fun k => flags.map fun a => sub (conj j (genS k a)) (genS k a))

def tileFixed (i : ℕ) : List Code :=
  [sub (mul (mul genE (genU i)) complement) (genU i),
    comm (genQ i) genE, comm (genQ i) genV, sub (mul genE (genQ i)) (mul (genU i) genV)] ++
  (directions.flatMap fun j => flags.map fun a => comm (genQ i) (genS j a))

def forbid (j i k : ℕ) : Code := mul (mul genE (genQ i)) (mul genE (conj j (genQ k)))

def pairBlock (a b : IndexedTile) : List Code :=
  sub (mul (genQ a.2) (genQ b.2)) (if a.2 = b.2 then genQ a.2 else zero) ::
  comm (genQ a.2) (genU b.2) ::
    ((if a.1.1.2.2.1 = b.1.1.2.2.2 then [] else [forbid 0 a.2 b.2]) ++
      (if a.1.1.1 = b.1.1.2.1 then [] else [forbid 1 a.2 b.2]))

def relators (rows : List TileRow) : List Code :=
  let xs := rows.zipIdx
  base ++ (sub (sum (xs.map fun r => genQ r.2)) one ::
    ((directions.flatMap fun j => dirFixed j ++ xs.map (fun r => sub (conj j (genU r.2)) (genU r.2))) ++
      (xs.flatMap fun a => tileFixed a.2 ++ xs.flatMap (pairBlock a))))

def markExpr (rows : List TileRow) : Code :=
  sum ((rows.zipIdx.filter fun r => r.1.2).map fun r => mul genE (genQ r.2))

def emit (rows : List TileRow) : Output := (relators rows, markExpr rows)

section Runtime

variable {X : Type} {enc : X ↪ List Bool}
@[fun_prop] theorem codeComm {a c : X → Code} (ha : ComputableInPolyTime a enc encCode)
    (hc : ComputableInPolyTime c enc encCode) :
    ComputableInPolyTime (fun x => comm (a x) (c x)) enc encCode :=
  codeSub (codeMul ha hc) (codeMul hc ha)

@[fun_prop] theorem codeConj {a : X → Code} (ha : ComputableInPolyTime a enc encCode) (j : ℕ) :
    ComputableInPolyTime (fun x => conj j (a x)) enc encCode :=
  codeMul (codeMul (const _) ha) (const _)

@[fun_prop] theorem codeForbid {i k : X → ℕ} (hi : ComputableInPolyTime i enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (j : ℕ) :
    ComputableInPolyTime (fun x => forbid j (i x) (k x)) enc encCode :=
  codeMul (codeMul (const _) (codeQ hi)) (codeMul (const _) (codeConj (codeQ hk) j))

theorem tileFixed_polytime {i : X → ℕ} (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => tileFixed (i x)) enc (encList encCode) := by
  unfold tileFixed
  apply listAppend'
  · exact (codeSub (codeMul (codeMul (const _) (codeU hi)) (const _)) (codeU hi)).cons'
      ((codeComm (codeQ hi) (const _)).cons'
        ((codeComm (codeQ hi) (const _)).cons'
          ((codeSub (codeMul (const _) (codeQ hi)) (codeMul (codeU hi) (const _))).cons' (const []))))
  · apply flatMapConst directions
    intro j _
    apply mapConst flags
    intro a _
    exact codeComm (codeQ hi) (const _)

theorem pairBlock_polytime :
    ComputableInPolyTime (fun p : IndexedTile × IndexedTile => pairBlock p.1 p.2)
      (encPair encIndexed encIndexed) (encList encCode) := by
  let ea := encPair encIndexed encIndexed
  have ha : ComputableInPolyTime (fun p : IndexedTile × IndexedTile => p.1) ea encIndexed := fst _ _
  have hb : ComputableInPolyTime (fun p : IndexedTile × IndexedTile => p.2) ea encIndexed := snd _ _
  have hi := unary_to_binary.comp ha.snd'
  have hk := unary_to_binary.comp hb.snd'
  have hhead : ComputableInPolyTime
      (fun p : IndexedTile × IndexedTile =>
        sub (mul (genQ p.1.2) (genQ p.2.2)) (if p.1.2 = p.2.2 then genQ p.1.2 else zero))
        ea encCode :=
    codeSub (codeMul (codeQ hi) (codeQ hk))
        (ite_decide (decide_eq' hi hk) (codeQ hi) (const zero))
  have htail : ComputableInPolyTime (fun p : IndexedTile × IndexedTile =>
      comm (genQ p.1.2) (genU p.2.2)) ea encCode :=
    codeComm (codeQ hi) (codeU hk)
  have hh : ComputableInPolyTime
      (fun p : IndexedTile × IndexedTile =>
        if p.1.1.1.2.2.1 = p.2.1.1.2.2.2 then [] else [forbid 0 p.1.2 p.2.2])
      ea (encList encCode) :=
    ite_decide (decide_eq' ha.fst'.fst'.snd'.snd'.fst' hb.fst'.fst'.snd'.snd'.snd')
      (const []) ((codeForbid hi hk 0).cons' (const []))
  have hv : ComputableInPolyTime
      (fun p : IndexedTile × IndexedTile =>
        if p.1.1.1.1 = p.2.1.1.2.1 then [] else [forbid 1 p.1.2 p.2.2])
      ea (encList encCode) :=
    ite_decide (decide_eq' ha.fst'.fst'.fst' hb.fst'.fst'.snd'.fst')
      (const []) ((codeForbid hi hk 1).cons' (const []))
  unfold pairBlock
  exact hhead.cons' (htail.cons' (listAppend' hh hv))

theorem relators_polytime :
    ComputableInPolyTime relators (encList encTileRow) (encList encCode) := by
  unfold relators
  apply listAppend' (const base)
  have hs : ComputableInPolyTime (fun x : List TileRow => sub (sum (x.zipIdx.map fun r => genQ r.2)) one)
      (encList encTileRow) encCode := by
    have hq : ComputableInPolyTime (fun r : IndexedTile => genQ r.2) encIndexed encCode :=
      codeQ (unary_to_binary.comp (snd _ _))
    exact codeSub (codeSum.comp ((map hq).comp number_polytime)) (const one)
  apply hs.cons'
  apply listAppend'
  · apply flatMapConst directions
    intro j _
    apply listAppend' (const (dirFixed j))
    have h : ComputableInPolyTime (fun r : IndexedTile => sub (conj j (genU r.2)) (genU r.2))
        encIndexed encCode :=
      codeSub (codeConj (codeU (unary_to_binary.comp (snd _ _))) j)
        (codeU (unary_to_binary.comp (snd _ _)))
    exact (map h).comp number_polytime
  · refine flatMapWithInput number_polytime ?_
    have hs := snd (encList encTileRow) encIndexed
    apply listAppend' (tileFixed_polytime (unary_to_binary.comp hs.snd'))
    exact flatMapWith pairBlock_polytime hs
      (number_polytime.comp (fst (encList encTileRow) encIndexed))

theorem markExpr_polytime :
    ComputableInPolyTime markExpr (encList encTileRow) encCode := by
  unfold markExpr
  have hq : ComputableInPolyTime (fun r : IndexedTile => mul genE (genQ r.2)) encIndexed encCode :=
    codeMul (const _) (codeQ (unary_to_binary.comp (snd _ _)))
  exact codeSum.comp ((map hq).comp ((filter (fst encTileRow encUnary |>.snd')).comp number_polytime))

theorem emit_polytime : ComputableInPolyTime emit (encList encTileRow) encOutput :=
  relators_polytime.prod markExpr_polytime

end Runtime
end HaltingLCS.NativeRelatorSyntax

#print axioms HaltingLCS.NativeRelatorSyntax.emit_polytime
