import NativeBinarySelectionCorrect
import NativeLiteralFiveTemplates
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeNamedPresentation

set_option maxHeartbeats 420000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSimpArgs false

/-! Native Section 3 additive completion, given the already serialized
original names in their prescribed order and their full binary label rows.
Original names are positional; equality of their labels never identifies them. -/

namespace HaltingLCS.NativeCodeExtras

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCoefficientRows HaltingLCS.NativeBinarySelection
open HaltingLCS.NativeWindowEnumeration (product_polytime)
open Papers.LowTotalDegree.BCSHalting

abbrev Input := ℕ × List Row
abbrev Key := ℕ × ℕ × ℕ
abbrev Gen := ℕ × ℕ × ℕ
abbrev Letter := Gen × Bool
abbrev Word := List Letter
abbrev WordTicket := Word × ℕ × ℕ
abbrev Args := Input × Key

def encInput : Input ↪ List Bool := encPair encUnary (encList encBits)
def encKey : Key ↪ List Bool := encPair encUnary (encPair encUnary encUnary)
abbrev encGen : Gen ↪ List Bool := encKey
def encLetter : Letter ↪ List Bool := encPair encGen encBool
abbrev encWord : Word ↪ List Bool := encList encLetter
def encWordTicket : WordTicket ↪ List Bool := encPair encWord (encPair encNat encNat)
def encArgs : Args ↪ List Bool := encPair encInput encKey

def squareKey (i : ℕ) : Key := (0,i,0)
def commuteKey (i j : ℕ) : Key := (1,i,j)
def anchorKey (g : ℕ) : Key := (2,g,0)
def stepKey (g i : ℕ) : Key := (3,g,i)
def finishKey (g : ℕ) : Key := (4,g,0)

def original (g : ℕ) : Gen := (0,g,0)
def basis (i : ℕ) : Gen := (1,i,0)
def auxiliary (g i : ℕ) : Gen := (2,g,i)

def rowAt (p : Input) (i : ℕ) : Row := p.2.getD i []
def weightAt (p : Input) (i : ℕ) : ℕ := (rowAt p i).count true
def isLong (p : Input) (i : ℕ) : Bool := decide (2 ≤ weightAt p i)
def longTags (p : Input) : List ℕ := (List.range p.2.length).filter (isLong p)

def slots (p : Input) : List ℕ := List.range p.1
def tags (p : Input) : List ℕ := List.range p.2.length

def extraKeys (p : Input) : List Key :=
  (slots p).map squareKey ++
  (WangPatchCompiler.product (slots p) (slots p)).map (fun x => commuteKey x.1 x.2) ++
  (longTags p).map anchorKey ++
  (WangPatchCompiler.product (longTags p) (slots p)).map (fun x => stepKey x.1 x.2) ++
  (tags p).map finishKey

theorem rowAt_polytime :
    ComputableInPolyTime (fun p : Input × ℕ => rowAt p.1 p.2)
      (encPair encInput encUnary) encBits :=
  listGetDWithInput (fst encInput encUnary).snd' (snd encInput encUnary) []

theorem weightAt_polytime :
    ComputableInPolyTime (fun p : Input × ℕ => weightAt p.1 p.2)
      (encPair encInput encUnary) encUnary :=
  bitsCountWithInput rowAt_polytime (const true)

theorem slots_polytime : ComputableInPolyTime slots encInput (encList encUnary) :=
  range.comp (fst encUnary (encList encBits))

theorem tags_polytime : ComputableInPolyTime tags encInput (encList encUnary) :=
  range.comp ((length_list encBits).comp (snd encUnary (encList encBits)))

theorem longTags_polytime : ComputableInPolyTime longTags encInput (encList encUnary) := by
  let e := encPair encInput encUnary
  have hv : ComputableInPolyTime (fun p : Input × ℕ => weightAt p.1 p.2) e encUnary :=
    weightAt_polytime
  have ht : ComputableInPolyTime (fun p : Input × ℕ => isLong p.1 p.2) e encBool :=
    unary_le' (const 2) hv
  exact filterWithInput tags_polytime ht

attribute [local irreducible] rowAt weightAt longTags slots tags

private theorem squareKey_polytime : ComputableInPolyTime squareKey encUnary encKey :=
  (const 0).prod (id'.prod (const 0))
private theorem commuteKey_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => commuteKey p.1 p.2) (encPair encUnary encUnary) encKey :=
  (const 1).prod id'
private theorem anchorKey_polytime : ComputableInPolyTime anchorKey encUnary encKey :=
  (const 2).prod (id'.prod (const 0))
private theorem stepKey_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => stepKey p.1 p.2) (encPair encUnary encUnary) encKey :=
  (const 3).prod id'
private theorem finishKey_polytime : ComputableInPolyTime finishKey encUnary encKey :=
  (const 4).prod (id'.prod (const 0))

theorem extraKeys_polytime : ComputableInPolyTime extraKeys encInput (encList encKey) := by
  have h₀ := (map squareKey_polytime).comp slots_polytime
  have h₁ := (map commuteKey_polytime).comp (product_polytime slots_polytime slots_polytime)
  have h₂ := (map anchorKey_polytime).comp longTags_polytime
  have h₃ := (map stepKey_polytime).comp (product_polytime longTags_polytime slots_polytime)
  have h₄ := (map finishKey_polytime).comp tags_polytime
  unfold extraKeys
  exact listAppend' (listAppend' (listAppend' (listAppend' h₀ h₁) h₂) h₃) h₄

def squareWord (i : ℕ) : Word := [(basis i,false),(basis i,false)]
def commuteWord (i j : ℕ) : Word :=
  [(basis i,false),(basis j,false),(basis i,true),(basis j,true)]
def anchorWord (g : ℕ) : Word := [(auxiliary g 0,false)]

def stepWord (p : Args) : Word :=
  let g := p.2.2.1
  let i := p.2.2.2
  if (rowAt p.1 g).getD i false then
    [(auxiliary g i,false),(basis i,false),(auxiliary g (i+1),true)]
  else [(auxiliary g i,false),(auxiliary g (i+1),true)]

def finishWord (p : Args) : Word :=
  let g := p.2.2.1
  let r := rowAt p.1 g
  let w := weightAt p.1 g
  if w = 0 then [(original g,false)]
  else if w = 1 then [(original g,false),(basis (r.idxOf true),true)]
  else [(original g,false),(auxiliary g p.1.1,true)]

def keyWord (p : Args) : Word :=
  if p.2.1 = 0 then squareWord p.2.2.1
  else if p.2.1 = 1 then commuteWord p.2.2.1 p.2.2.2
  else if p.2.1 = 2 then anchorWord p.2.2.1
  else if p.2.1 = 3 then stepWord p
  else if p.2.1 = 4 then finishWord p
  else []

private theorem original_polytime : ComputableInPolyTime original encUnary encGen :=
  (const 0).prod (id'.prod (const 0))
private theorem basis_polytime : ComputableInPolyTime basis encUnary encGen :=
  (const 1).prod (id'.prod (const 0))
private theorem auxiliary_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => auxiliary p.1 p.2) (encPair encUnary encUnary) encGen :=
  (const 2).prod id'

private theorem squareWord_polytime : ComputableInPolyTime squareWord encUnary encWord := by
  have h := basis_polytime.prod (const false : ComputableInPolyTime (fun _ : ℕ => false) encUnary encBool)
  exact h.cons' (h.cons' (const []))

private theorem commuteWord_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => commuteWord p.1 p.2)
      (encPair encUnary encUnary) encWord := by
  let hi := basis_polytime.comp (fst encUnary encUnary)
  let hj := basis_polytime.comp (snd encUnary encUnary)
  exact (hi.prod (const false)).cons' ((hj.prod (const false)).cons'
    ((hi.prod (const true)).cons' ((hj.prod (const true)).cons' (const []))))

private theorem anchorWord_polytime : ComputableInPolyTime anchorWord encUnary encWord :=
  ((auxiliary_polytime.comp (id'.prod (const 0))).prod (const false)).cons' (const [])

private theorem stepWord_polytime : ComputableInPolyTime stepWord encArgs encWord := by
  let hp := fst encInput encKey
  let hg := (snd encInput encKey).snd'.fst'
  let hi := (snd encInput encKey).snd'.snd'
  have hr := rowAt_polytime.comp (hp.prod hg)
  let hu := hi
  have hbit := bitsGetDWithInput hr hu false
  have hfirst := (auxiliary_polytime.comp (hg.prod hi)).prod
    (const false : ComputableInPolyTime (fun _ : Args => false) encArgs encBool)
  have hlast := (auxiliary_polytime.comp (hg.prod (unary_add' hi (const 1)))).prod
    (const true : ComputableInPolyTime (fun _ : Args => true) encArgs encBool)
  have hmiddle := (basis_polytime.comp hi).prod
    (const false : ComputableInPolyTime (fun _ : Args => false) encArgs encBool)
  unfold stepWord
  exact hbit.ite (hfirst.cons' (hmiddle.cons' (hlast.cons' (const []))))
    (hfirst.cons' (hlast.cons' (const [])))

private theorem finishWord_polytime : ComputableInPolyTime finishWord encArgs encWord := by
  let hp := fst encInput encKey
  let hg := (snd encInput encKey).snd'.fst'
  let hu := hg
  have hrow := rowAt_polytime.comp (hp.prod hu)
  have hw := weightAt_polytime.comp (hp.prod hu)
  have hfirst := (original_polytime.comp hg).prod
    (const false : ComputableInPolyTime (fun _ : Args => false) encArgs encBool)
  have hidx : ComputableInPolyTime (fun p : Args => (rowAt p.1 p.2.2.1).idxOf true) encArgs encUnary :=
    idxOfWithInput (encA := encBool) (bitsToList.comp hrow) (const true)
  have hb := (basis_polytime.comp hidx).prod
    (const true : ComputableInPolyTime (fun _ : Args => true) encArgs encBool)
  have haux := (auxiliary_polytime.comp (hg.prod hp.fst')).prod
    (const true : ComputableInPolyTime (fun _ : Args => true) encArgs encBool)
  unfold finishWord
  exact ite_decide (decide_eq' hw (const 0)) (hfirst.cons' (const []))
    (ite_decide (decide_eq' hw (const 1)) (hfirst.cons' (hb.cons' (const [])))
      (hfirst.cons' (haux.cons' (const []))))

attribute [local irreducible] squareWord commuteWord anchorWord stepWord finishWord

theorem keyWord_polytime : ComputableInPolyTime keyWord encArgs encWord := by
  let ht := (snd encInput encKey).fst'
  let hg := (snd encInput encKey).snd'.fst'
  let hi := (snd encInput encKey).snd'.snd'
  unfold keyWord
  exact ite_decide (decide_eq' ht (const 0)) (squareWord_polytime.comp hg) <|
    ite_decide (decide_eq' ht (const 1)) (commuteWord_polytime.comp (hg.prod hi)) <|
    ite_decide (decide_eq' ht (const 2)) (anchorWord_polytime.comp hg) <|
    ite_decide (decide_eq' ht (const 3)) stepWord_polytime <|
    ite_decide (decide_eq' ht (const 4)) finishWord_polytime (const [])

def extraWords (p : Input) : List Word := (extraKeys p).map (fun k => keyWord (p,k))
theorem extraWords_polytime : ComputableInPolyTime extraWords encInput (encList encWord) :=
  mapWithInput extraKeys_polytime keyWord_polytime

def uniform (p : Input) : List WordTicket :=
  (extraWords p).map (fun w => (w,1,(extraKeys p).length))

theorem uniform_polytime : ComputableInPolyTime uniform encInput (encList encWordTicket) := by
  let e := encPair encInput encWord
  have hd := unary_to_binary.comp ((length_list encKey).comp extraKeys_polytime)
  have hr : ComputableInPolyTime
      (fun p : Input × Word => (p.2,1,(extraKeys p.1).length)) e encWordTicket :=
    (snd encInput encWord).prod ((const 1).prod (hd.comp (fst encInput encWord)))
  exact mapWithInput extraWords_polytime hr

theorem uniform_length (p : Input) : (uniform p).length = (extraKeys p).length := by
  simp only [uniform, extraWords, List.length_map]

theorem uniform_mem {p : Input} {t : WordTicket} :
    t ∈ uniform p ↔ ∃ k ∈ extraKeys p, t = (keyWord (p,k),1,(extraKeys p).length) := by
  simp only [uniform, extraWords, List.map_map, List.mem_map, Function.comp_def, eq_comm]

end HaltingLCS.NativeCodeExtras

#print axioms HaltingLCS.NativeCodeExtras.extraKeys_polytime
#print axioms HaltingLCS.NativeCodeExtras.keyWord_polytime
#print axioms HaltingLCS.NativeCodeExtras.uniform_polytime
