import NativeGridComplexPostfix
import NativeGridEffective

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes Primrec

/-- Index-bearing finite matrix operations on raw natural number domains:
out-of-range arguments do not occur in the emitted residual. -/
def rangeSum (m : ℕ) (f : ℕ → Program) : Program :=
  sumProgramsRight ((List.range m).map f)

def rangeCSum (m : ℕ) (f : ℕ → CProgram) : CProgram :=
  cpSum ((List.range m).map f)

theorem rangeSum_rec {A : Type} [Primcodable A] {m : A → ℕ} {f : A → ℕ → Program}
    (hm : Primrec m) (hf : Primrec₂ f) : Primrec (fun a => rangeSum (m a) (f a)) :=
  sumProgramsRight_rec.comp (list_map (list_range.comp hm) hf)

theorem rangeCSum_rec {A : Type} [Primcodable A] {m : A → ℕ} {f : A → ℕ → CProgram}
    (hm : Primrec m) (hf : Primrec₂ f) : Primrec (fun a => rangeCSum (m a) (f a)) :=
  cpSum_rec.comp (list_map (list_range.comp hm) hf)

abbrev CPMat := ℕ → ℕ → CProgram

def cpGram (m : ℕ) (K : CPMat) (i j : ℕ) : CProgram :=
  rangeCSum m fun k => cpMul (cpConj (K k i)) (K k j)

theorem cpGram_rec {A : Type} [Primcodable A] {m : A → ℕ} {K : A → ℕ × ℕ → CProgram}
    (hm : Primrec m) (hK : Primrec₂ K) :
    Primrec₂ (fun a (ij : ℕ × ℕ) => cpGram (m a) (fun k i => K a (k,i)) ij.1 ij.2) := by
  let U := (A × (ℕ × ℕ)) × ℕ
  have ha : Primrec (fun q : U => q.1.1) := fst.comp fst
  have hk : Primrec (fun q : U => q.2) := snd
  have hi : Primrec (fun q : U => q.1.2.1) := fst.comp (snd.comp fst)
  have hj : Primrec (fun q : U => q.1.2.2) := snd.comp (snd.comp fst)
  exact (rangeCSum_rec (hm.comp fst)
    ((cpMul_rec.comp (cpConj_rec.comp (hK.comp ha (hk.pair hi)))
      (hK.comp ha (hk.pair hj))).to₂)).to₂

def cpTrace (m : ℕ) (K : CPMat) : CProgram := rangeCSum m fun i => K i i

theorem cpTrace_rec {A : Type} [Primcodable A] {m : A → ℕ} {K : A → ℕ × ℕ → CProgram}
    (hm : Primrec m) (hK : Primrec₂ K) :
    Primrec (fun a => cpTrace (m a) (fun i j => K a (i,j))) :=
  rangeCSum_rec hm ((hK.comp fst (snd.pair snd)).to₂)

def cpTraceProduct (m : ℕ) (K L : CPMat) : CProgram :=
  rangeCSum m fun i => rangeCSum m fun j => cpMul (K i j) (L j i)

theorem cpTraceProduct_rec {A : Type} [Primcodable A] {m : A → ℕ}
    {K L : A → ℕ × ℕ → CProgram}
    (hm : Primrec m) (hK : Primrec₂ K) (hL : Primrec₂ L) :
    Primrec (fun a => cpTraceProduct (m a) (fun i j => K a (i,j)) (fun i j => L a (i,j))) := by
  let U := (A × ℕ) × ℕ
  have ha : Primrec (fun q : U => q.1.1) := fst.comp fst
  have hi : Primrec (fun q : U => q.1.2) := snd.comp fst
  have hj : Primrec (fun q : U => q.2) := snd
  exact rangeCSum_rec hm ((rangeCSum_rec (hm.comp fst)
    ((cpMul_rec.comp (hK.comp ha (hi.pair hj)) (hL.comp ha (hj.pair hi))).to₂)).to₂)

def cpKron (q : ℕ) (K L : CPMat) (i j : ℕ) : CProgram :=
  cpMul (K (i / q) (j / q)) (L (i % q) (j % q))

theorem cpKron_rec {A : Type} [Primcodable A] {q : A → ℕ} {K L : A → ℕ × ℕ → CProgram}
    (hq : Primrec q) (hK : Primrec₂ K) (hL : Primrec₂ L) :
    Primrec₂ (fun a (ij : ℕ × ℕ) =>
      cpKron (q a) (fun i j => K a (i,j)) (fun i j => L a (i,j)) ij.1 ij.2) := by
  let U := A × (ℕ × ℕ)
  have hi : Primrec (fun z : U => z.2.1) := fst.comp snd
  have hj : Primrec (fun z : U => z.2.2) := snd.comp snd
  have hq' := hq.comp (fst : Primrec (Prod.fst : U → A))
  exact (cpMul_rec.comp
    (hK.comp fst ((nat_div.comp hi hq').pair (nat_div.comp hj hq')))
    (hL.comp fst ((nat_mod.comp hi hq').pair (nat_mod.comp hj hq')))).to₂

def cpMeasurementError (m a : ℕ) (K : ℕ → CPMat) : Program :=
  rangeSum m fun i => rangeSum m fun j => cpError (cpSub
    (rangeCSum a fun k => K k i j) (if i = j then cpOne else cpZero))

theorem cpMeasurementError_rec {A : Type} [Primcodable A] {m a : A → ℕ}
    {K : A → ℕ × ℕ × ℕ → CProgram}
    (hm : Primrec m) (ha : Primrec a) (hK : Primrec₂ K) :
    Primrec (fun p => cpMeasurementError (m p) (a p) (fun k i j => K p (k,i,j))) := by
  let U := (A × ℕ) × ℕ
  let V := U × ℕ
  have hu : Primrec (fun z : U => z.1.1) := fst.comp fst
  have hi : Primrec (fun z : U => z.1.2) := snd.comp fst
  have hs : Primrec (fun z : U => rangeCSum (a z.1.1) (fun k => K z.1.1 (k,z.1.2,z.2))) :=
    rangeCSum_rec (ha.comp hu)
      ((hK.comp (hu.comp (fst : Primrec (Prod.fst : V → U)))
         (snd.pair ((hi.comp fst).pair (snd.comp fst)))).to₂)
  have hd : Primrec (fun z : U => if z.1.2 = z.2 then cpOne else cpZero) :=
    (Primrec.cond ((Primrec.eq.comp hi snd).decide) (const cpOne) (const cpZero)).of_eq fun z => by
      by_cases h : z.1.2 = z.2 <;> simp [h]
  exact rangeSum_rec hm ((rangeSum_rec (hm.comp fst) ((cpError_rec.comp
    (cpSub_rec.comp hs hd)).to₂)).to₂)

end HaltingLCS.NativeGridFeasibility
