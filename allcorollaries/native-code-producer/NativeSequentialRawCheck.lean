import NativeSequentialRawPath
import NativeSequentialRawUnitary

/-! Primitive recursive exact certificate predicate of a tabulated
adaptive verifier. A finite transcript compiler supplies the accepting
path list and the number of verifier seeds (not the number of paths). -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeSequentialRawPath
open MIPRE.ValueApprox Primrec
open NativeSequentialRawUnitary (IsUnitaryRaw isUnitaryRaw_rec)

abbrev ProgramData := ℕ × ℕ × ℕ × ℕ × ℕ × List Path
abbrev Candidate := ℕ × Gates × Vec

def globalDim (D : ProgramData) : ℕ := D.1
def localDim (D : ProgramData) : ℕ := D.2.1
def historyCount (D : ProgramData) : ℕ := D.2.2.1
def seedCount (D : ProgramData) : ℕ := D.2.2.2.1
def maxDepth (D : ProgramData) : ℕ := D.2.2.2.2.1
def paths (D : ProgramData) : List Path := D.2.2.2.2.2

def scoreCtx (D : ProgramData) (c : Candidate) : ScoreCtx :=
  (globalDim D,c.1,maxDepth D,c.2.1,c.2.2,paths D)

def rawValid (D : ProgramData) (c : Candidate) : Prop :=
  0 < c.1 ∧
    (∀ i < historyCount D, IsUnitaryRaw (c.2.1.getD i []) (localDim D) c.1) ∧
    PInt.Lt' PInt.zero (outputNorm (globalDim D) c.2.2)

def check (D : ProgramData) (p q : ℕ) (c : Candidate) : Prop :=
  rawValid D c ∧ PInt.Lt'
    (PInt.mul (PInt.ofNat (p * seedCount D * c.1^(2*maxDepth D)))
      (outputNorm (globalDim D) c.2.2))
    (PInt.mul (PInt.ofNat q) (totalNumer (scoreCtx D c)))

abbrev Ctx := (ProgramData × ℕ × ℕ) × Candidate

theorem check_rec : PrimrecPred (fun z : Ctx => check z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let d : Primrec (fun z : Ctx => z.1.1) := fst.comp fst
  let cs : Primrec (fun z : Ctx => seedCount z.1.1) := fst.comp (snd.comp (snd.comp (snd.comp d)))
  let cm : Primrec (fun z : Ctx => maxDepth z.1.1) := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp d))))
  let cn : Primrec (fun z : Ctx => globalDim z.1.1) := fst.comp d
  let cd : Primrec (fun z : Ctx => localDim z.1.1) := fst.comp (snd.comp d)
  let ch : Primrec (fun z : Ctx => historyCount z.1.1) := fst.comp (snd.comp (snd.comp d))
  let cp : Primrec (fun z : Ctx => paths z.1.1) := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp d))))
  let k : Primrec (fun z : Ctx => z.2.1) := fst.comp snd
  let g : Primrec (fun z : Ctx => z.2.2.1) := fst.comp (snd.comp snd)
  let v : Primrec (fun z : Ctx => z.2.2.2) := snd.comp (snd.comp snd)
  let p : Primrec (fun z : Ctx => z.1.2.1) := fst.comp (snd.comp fst)
  let q : Primrec (fun z : Ctx => z.1.2.2) := snd.comp (snd.comp fst)
  have hn := outputNorm_rec.comp cn v
  have hu : PrimrecRel fun (z : Ctx) i =>
      IsUnitaryRaw (z.2.2.1.getD i []) (localDim z.1.1) z.2.1 :=
    (isUnitaryRaw_rec.comp (((list_getD []).comp (g.comp fst) snd).pair
      ((cd.comp fst).pair (k.comp fst))))
  have hvalid := (nat_lt.comp (const 0) k).and
    ((primrecPred_forall_lt ch hu).and (PInt.primrecRel_lt'.comp (const PInt.zero) hn))
  have hb := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp k (nat_mul.comp (const 2) cm)
  have hcoef := nat_mul.comp (nat_mul.comp p cs) hb
  have hsum := totalNumer_rec.comp (cn.pair (k.pair (cm.pair (g.pair (v.pair cp)))))
  have hcheck := PInt.primrecRel_lt'.comp
    (PInt.primrec_mul.comp (PInt.primrec_ofNat.comp hcoef) hn)
    (PInt.primrec_mul.comp (PInt.primrec_ofNat.comp q) hsum)
  exact (hvalid.and hcheck).of_eq fun _ => Iff.rfl

theorem check_re :
    REPred fun z : ProgramData × ℕ × ℕ => ∃ c, check z.1 z.2.1 z.2.2 c :=
  REPred.of_primrecRel_exists check_rec

end HaltingLCS.NativeSequentialRawPath
#print axioms HaltingLCS.NativeSequentialRawPath.check_re
