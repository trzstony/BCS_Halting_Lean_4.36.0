import NativeRelatorSyntax

/-! Prefix compiler for the new quadratic relation list on the *actual*
palette wire. Its new letters use tags 6, 7, and 8. The original tags keep
their meaning, and allowed/diagonal constraints produce explicit zero slots. -/
namespace HaltingLCS.NativeQuadraticPrefix
open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeRelatorSyntax HaltingLCS.NativePaletteEncoding

def genA (j : ℕ) : Code := var (6,j,false)
def genP (i : ℕ) : Code := var (7,i,false)
def genH (i : ℕ) (j : Bool) : Code := var (8,i,j)

def base : List Code :=
  [sub (mul genE genE) genE, sub genV (mul complement genV),
    comm (genS 0 false) (genS 1 false), comm (genT 0 false) (genT 1 false)]

def dirFixed (j : ℕ) : List Code :=
  [sub (genS j false) (mul complement (genS j false)),
    sub (genS j true) (mul complement (genS j true)),
    sub (mul (genS j true) (genS j false)) complement,
    sub (mul (genS j false) (genS j true)) complement,
    sub (mul (genT j true) (genT j false)) one,
    sub (mul (genT j false) (genT j true)) one,
    comm (genT j false) genE,
    sub (mul (genT j false) genV) (mul (genA j) (genT j false))] ++
  (directions.flatMap fun k => flags.map fun a => comm (genT j false) (genS k a))

def tileFixed (i : ℕ) : List Code :=
  [sub (genU i) (mul genE (genU i)),
    sub (mul (genQ i) (genQ i)) (genQ i),
    comm (genQ i) genE, comm (genQ i) genV,
    sub (genP i) (mul (genU i) genV)] ++
  (directions.flatMap fun j => flags.map fun a => comm (genQ i) (genS j a))

def pairBlock (a b : IndexedTile) : List Code :=
  [(if a.2 = b.2 then zero else mul (genQ a.2) (genQ b.2)),
    comm (genQ a.2) (genU b.2),
    (if a.1.1.2.2.1 = b.1.1.2.2.2 then zero else mul (genH a.2 false) (genQ b.2)),
    (if a.1.1.1 = b.1.1.2.1 then zero else mul (genH a.2 true) (genQ b.2))]

def rightBase : List Code := [sub genV (mul genV genE)]
def extraDir (j : ℕ) : List Code :=
  [sub (genS j false) (mul (genS j false) complement),
    sub (genS j true) (mul (genS j true) complement),
    sub (genA j) (mul (genS j false) genV)]

def extraTile (i : ℕ) : List Code :=
  [sub (genU i) (mul (genU i) complement),
    sub (genP i) (mul genE (genQ i)),
    sub (genH i false) (mul (genP i) (genT 0 false)),
    sub (genH i true) (mul (genP i) (genT 1 false))]

def relators (rows : List TileRow) : List Code :=
  let xs := rows.zipIdx
  (base ++ (sub (sum (xs.map fun r => genQ r.2)) one ::
    ((directions.flatMap fun j => dirFixed j ++
      xs.map (fun r => comm (genT j false) (genU r.2))) ++
      (xs.flatMap fun a => tileFixed a.2 ++ xs.flatMap (pairBlock a))))) ++
  ((rightBase ++ directions.flatMap extraDir) ++ xs.flatMap (fun a => extraTile a.2))

def markExpr (rows : List TileRow) : Code :=
  sum ((rows.zipIdx.filter fun r => r.1.2).map fun r => genP r.2)

def emit (rows : List TileRow) : Output := (relators rows, markExpr rows)

section Runtime
variable {X : Type} {enc : X ↪ List Bool}

theorem codeP {i : X → ℕ} (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => genP (i x)) enc encCode :=
  codeVar ((const 7).prod (hi.prod (const false)))

theorem codeH {i : X → ℕ} (hi : ComputableInPolyTime i enc encNat) (j : Bool) :
    ComputableInPolyTime (fun x => genH (i x) j) enc encCode :=
  codeVar ((const 8).prod (hi.prod (const j)))

theorem tileFixed_polytime {i : X → ℕ} (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => tileFixed (i x)) enc (encList encCode) := by
  unfold tileFixed
  apply listAppend'
  · exact (codeSub (codeU hi) (codeMul (const _) (codeU hi))).cons'
      ((codeSub (codeMul (codeQ hi) (codeQ hi)) (codeQ hi)).cons'
      ((codeComm (codeQ hi) (const _)).cons'
      ((codeComm (codeQ hi) (const _)).cons'
      ((codeSub (codeP hi) (codeMul (codeU hi) (const _))).cons' (const [])))))
  · apply flatMapConst directions
    intro j _
    apply mapConst flags
    intro a _
    exact codeComm (codeQ hi) (const _)

theorem extraTile_polytime {i : X → ℕ} (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => extraTile (i x)) enc (encList encCode) := by
  unfold extraTile
  exact (codeSub (codeU hi) (codeMul (codeU hi) (const _))).cons'
    ((codeSub (codeP hi) (codeMul (const _) (codeQ hi))).cons'
    ((codeSub (codeH hi false) (codeMul (codeP hi) (const _))).cons'
    ((codeSub (codeH hi true) (codeMul (codeP hi) (const _))).cons' (const []))))

theorem pairBlock_polytime :
    ComputableInPolyTime (fun p : IndexedTile × IndexedTile => pairBlock p.1 p.2)
      (encPair encIndexed encIndexed) (encList encCode) := by
  let ea := encPair encIndexed encIndexed
  have ha : ComputableInPolyTime (fun p : IndexedTile × IndexedTile => p.1) ea encIndexed := fst _ _
  have hb : ComputableInPolyTime (fun p : IndexedTile × IndexedTile => p.2) ea encIndexed := snd _ _
  have hi := unary_to_binary.comp ha.snd'
  have hk := unary_to_binary.comp hb.snd'
  have hhead := ite_decide (decide_eq' hi hk) (const zero) (codeMul (codeQ hi) (codeQ hk))
  have htail := codeComm (codeQ hi) (codeU hk)
  have hh := ite_decide (decide_eq' ha.fst'.fst'.snd'.snd'.fst' hb.fst'.fst'.snd'.snd'.snd')
      (const zero) (codeMul (codeH hi false) (codeQ hk))
  have hv := ite_decide (decide_eq' ha.fst'.fst'.fst' hb.fst'.fst'.snd'.fst')
      (const zero) (codeMul (codeH hi true) (codeQ hk))
  unfold pairBlock
  exact hhead.cons' (htail.cons' (hh.cons' (hv.cons' (const []))))

theorem relators_polytime :
    ComputableInPolyTime relators (encList encTileRow) (encList encCode) := by
  unfold relators
  apply listAppend'
  · apply listAppend' (const base)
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
      have h : ComputableInPolyTime (fun r : IndexedTile => comm (genT j false) (genU r.2))
          encIndexed encCode :=
        codeComm (const _) (codeU (unary_to_binary.comp (snd _ _)))
      exact (map h).comp number_polytime
    · refine flatMapWithInput number_polytime ?_
      have hs := snd (encList encTileRow) encIndexed
      apply listAppend' (tileFixed_polytime (unary_to_binary.comp hs.snd'))
      exact flatMapWith pairBlock_polytime hs
        (number_polytime.comp (fst (encList encTileRow) encIndexed))
  · apply listAppend' (const (rightBase ++ directions.flatMap extraDir))
    have h : ComputableInPolyTime (fun r : IndexedTile => extraTile r.2)
        encIndexed (encList encCode) := extraTile_polytime (unary_to_binary.comp (snd _ _))
    exact flatMapWithInput number_polytime (h.comp (snd (encList encTileRow) encIndexed))

theorem markExpr_polytime : ComputableInPolyTime markExpr (encList encTileRow) encCode := by
  unfold markExpr
  have hq : ComputableInPolyTime (fun r : IndexedTile => genP r.2) encIndexed encCode :=
    codeP (unary_to_binary.comp (snd _ _))
  exact codeSum.comp ((map hq).comp ((filter (fst encTileRow encUnary |>.snd')).comp number_polytime))

theorem emit_polytime : ComputableInPolyTime emit (encList encTileRow) encOutput :=
  relators_polytime.prod markExpr_polytime
end Runtime

#print axioms emit_polytime
end HaltingLCS.NativeQuadraticPrefix
