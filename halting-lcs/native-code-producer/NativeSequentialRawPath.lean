import MIPRE.Foundations.ValueApprox.RE

/-! Primitive-recursive numerator arithmetic for finite sequential quantum
transcripts. A path step names one history-selected local unitary and a
sparse lift: its global matrix entry is zero or one designated local matrix
entry. This covers a tensor-factor insertion with a basis-message projection.
No claim here that a protocol is enumerated from a concrete verifier. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace HaltingLCS.NativeSequentialRawPath
open MIPRE.ValueApprox Primrec

abbrev Sparse := List (List (Option (ℕ × ℕ)))
abbrev Step := ℕ × Sparse
abbrev Gates := List GMat
abbrev Vec := List GInt
abbrev Path := List Step

def liftEntry (g : Gates) (s : Step) (i j : ℕ) : GInt :=
  (((s.2.getD i []).getD j none).map
    (fun p => entry (g.getD s.1 []) p.1 p.2)).getD GInt.zero

abbrev EntryCtx := Gates × Step × ℕ × ℕ

theorem liftEntry_rec : Primrec fun p : EntryCtx => liftEntry p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hg : Primrec fun p : EntryCtx => p.1 := fst
  have hs : Primrec fun p : EntryCtx => p.2.1 := fst.comp snd
  have hi : Primrec fun p : EntryCtx => p.2.2.1 := fst.comp (snd.comp snd)
  have hj : Primrec fun p : EntryCtx => p.2.2.2 := snd.comp (snd.comp snd)
  have hm : Primrec fun p : EntryCtx => p.1.getD p.2.1.1 [] :=
    (list_getD []).comp hg (fst.comp hs)
  have hr : Primrec fun p : EntryCtx => p.2.1.2.getD p.2.2.1 [] :=
    (list_getD []).comp (snd.comp hs) hi
  have hc := (list_getD none).comp hr hj
  exact option_getD.comp
    (option_map hc ((primrec_entry.comp ((hm.comp fst).pair snd))).to₂)
    (const GInt.zero)

def pushVec (n : ℕ) (g : Gates) (s : Step) (v : Vec) : Vec :=
  (List.range n).map fun i => gsum n fun j =>
    GInt.mul (liftEntry g s i j) (vget v j)

abbrev PushCtx := ℕ × Gates × Step × Vec

theorem pushVec_rec : Primrec fun p : PushCtx => pushVec p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hn : Primrec (fun p : PushCtx => p.1) := fst
  have hg : Primrec (fun p : PushCtx => p.2.1) := fst.comp snd
  have hs : Primrec (fun p : PushCtx => p.2.2.1) := fst.comp (snd.comp snd)
  have hv : Primrec (fun p : PushCtx => p.2.2.2) := snd.comp (snd.comp snd)
  have hentry : Primrec fun p : (PushCtx × ℕ) × ℕ =>
      liftEntry p.1.1.2.1 p.1.1.2.2.1 p.1.2 p.2 :=
    liftEntry_rec.comp ((hg.comp (fst.comp fst)).pair
      ((hs.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)))
  have hvec : Primrec fun p : (PushCtx × ℕ) × ℕ => vget p.1.1.2.2.2 p.2 :=
    primrec_vget.comp ((hv.comp (fst.comp fst)).pair snd)
  exact list_map (list_range.comp hn)
    ((primrec_gsum (hn.comp fst) (GInt.primrec_mul.comp hentry hvec).to₂)).to₂

/-- Paths are stored in reverse chronological order to use right folds. -/
def runPath (n : ℕ) (g : Gates) (v : Vec) (p : Path) : Vec :=
  p.foldr (pushVec n g) v

abbrev RunCtx := ℕ × Gates × Vec × Path

theorem runPath_rec : Primrec fun p : RunCtx => runPath p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  list_foldr (snd.comp (snd.comp snd)) (fst.comp (snd.comp snd))
    (pushVec_rec.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair snd))).to₂

def outputNorm (n : ℕ) (v : Vec) : PInt :=
  psum n fun i => (GInt.mul (GInt.conj (vget v i)) (vget v i)).1

theorem outputNorm_rec : Primrec₂ outputNorm := by
  have h : Primrec fun p : (ℕ × Vec) × ℕ => vget p.1.2 p.2 :=
    primrec_vget.comp ((snd.comp fst).pair snd)
  exact (primrec_psum fst ((fst.comp (GInt.primrec_mul.comp (GInt.primrec_conj.comp h) h)).to₂)).to₂

/-- Parameters: dimension, common denominator k, max path depth, gates,
initial state, and accepting paths with multiplicity. Each path numerator
is multiplied by k^(2*(maxDepth-length path)), so all share one denominator. -/
abbrev ScoreCtx := ℕ × ℕ × ℕ × Gates × Vec × List Path

def pathNumer (C : ScoreCtx) (p : Path) : PInt :=
  PInt.mul (PInt.ofNat (C.2.1 ^ (2*(C.2.2.1-p.length))))
    (outputNorm C.1 (runPath C.1 C.2.2.2.1 C.2.2.2.2.1 p))

def totalNumer (C : ScoreCtx) : PInt :=
  PInt.sum (C.2.2.2.2.2.map fun p => pathNumer C p)

theorem pathNumer_rec : Primrec₂ pathNumer := by
  let n : Primrec (fun C : ScoreCtx × Path => C.1.1) := fst.comp fst
  let k : Primrec (fun C : ScoreCtx × Path => C.1.2.1) := fst.comp (snd.comp fst)
  let m : Primrec (fun C : ScoreCtx × Path => C.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  let g : Primrec (fun C : ScoreCtx × Path => C.1.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp fst)))
  let v : Primrec (fun C : ScoreCtx × Path => C.1.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  let hpow := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp k (nat_mul.comp (const 2) (nat_sub.comp m (list_length.comp snd)))
  exact (PInt.primrec_mul.comp (PInt.primrec_ofNat.comp hpow)
    (outputNorm_rec.comp n (runPath_rec.comp (n.pair (g.pair (v.pair snd)))))).to₂

theorem totalNumer_rec : Primrec totalNumer :=
  PInt.primrec_sum.comp (list_map (snd.comp (snd.comp (snd.comp (snd.comp snd)))) pathNumer_rec)

end HaltingLCS.NativeSequentialRawPath
#print axioms HaltingLCS.NativeSequentialRawPath.totalNumer_rec
