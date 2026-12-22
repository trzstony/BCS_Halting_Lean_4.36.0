import NativeGridNumericGameDefs

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes Primrec

theorem stateGram_rec : Primrec₂ (fun s (ij : ℕ × ℕ) => stateGram s ij.1 ij.2) := by
  unfold stateGram
  exact cpGram_rec dj_rec stateFactor_rec

private theorem alicePartialGram_rec :
    Primrec₂ (fun (sxa : Board × ℕ × ℕ) (ij : ℕ × ℕ) =>
      aliceGram sxa.1 sxa.2.1 sxa.2.2 ij.1 ij.2) := by
  let U := Board × ℕ × ℕ
  let V := U × (ℕ × ℕ)
  have hs : Primrec (fun p : V => p.1.1) := fst.comp fst
  have hx : Primrec (fun p : V => p.1.2.1) := fst.comp (snd.comp fst)
  have ha : Primrec (fun p : V => p.1.2.2) := snd.comp (snd.comp fst)
  have h : Primrec₂ (fun (p : U) (ki : ℕ × ℕ) =>
      aliceFactor p.1 p.2.1 p.2.2 ki.1 ki.2) :=
    (aliceFactor_rec.comp hs (hx.pair (ha.pair snd))).to₂
  have hR := cpGram_rec (A := U) (m := fun p => dp p.1)
    (K := fun p ki => aliceFactor p.1 p.2.1 p.2.2 ki.1 ki.2) (dp_rec.comp fst) h
  exact hR

private theorem bobPartialGram_rec :
    Primrec₂ (fun (syb : Board × ℕ × ℕ) (ij : ℕ × ℕ) =>
      bobGram syb.1 syb.2.1 syb.2.2 ij.1 ij.2) := by
  let U := Board × ℕ × ℕ
  let V := U × (ℕ × ℕ)
  have hs : Primrec (fun p : V => p.1.1) := fst.comp fst
  have hx : Primrec (fun p : V => p.1.2.1) := fst.comp (snd.comp fst)
  have ha : Primrec (fun p : V => p.1.2.2) := snd.comp (snd.comp fst)
  have h : Primrec₂ (fun (p : U) (ki : ℕ × ℕ) =>
      bobFactor p.1 p.2.1 p.2.2 ki.1 ki.2) :=
    (bobFactor_rec.comp hs (hx.pair (ha.pair snd))).to₂
  have hR := cpGram_rec (A := U) (m := fun p => dq p.1)
    (K := fun p ki => bobFactor p.1 p.2.1 p.2.2 ki.1 ki.2) (dq_rec.comp fst) h
  exact hR

theorem aliceGram_rec : Primrec₂ (fun s (xaij : ℕ × ℕ × ℕ × ℕ) =>
    aliceGram s xaij.1 xaij.2.1 xaij.2.2.1 xaij.2.2.2) := by
  unfold aliceGram
  exact (alicePartialGram_rec.comp (fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd))))
    (snd.comp (snd.comp snd))).to₂

theorem bobGram_rec : Primrec₂ (fun s (ybij : ℕ × ℕ × ℕ × ℕ) =>
    bobGram s ybij.1 ybij.2.1 ybij.2.2.1 ybij.2.2.2) := by
  unfold bobGram
  exact (bobPartialGram_rec.comp (fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd))))
    (snd.comp (snd.comp snd))).to₂

theorem cpOutcome_rec : Primrec₂ (fun s (xyab : ℕ × ℕ × ℕ × ℕ) =>
    cpOutcome s xyab.1 xyab.2.1 xyab.2.2.1 xyab.2.2.2) := by
  let U := Board × (ℕ × ℕ × ℕ × ℕ)
  let V := U × (ℕ × ℕ)
  have hboard : Primrec (fun p : V => p.1.1) := fst.comp fst
  have halice : Primrec₂ (fun (p : U) (ij : ℕ × ℕ) =>
      aliceGram p.1 p.2.1 p.2.2.2.1 ij.1 ij.2) :=
    (aliceGram_rec.comp hboard ((fst.comp (snd.comp fst)).pair
      ((fst.comp (snd.comp (snd.comp (snd.comp fst)))).pair snd))).to₂
  have hbob : Primrec₂ (fun (p : U) (ij : ℕ × ℕ) =>
      bobGram p.1 p.2.2.1 p.2.2.2.2 ij.1 ij.2) :=
    (bobGram_rec.comp hboard ((fst.comp (snd.comp (snd.comp fst))).pair
      ((snd.comp (snd.comp (snd.comp (snd.comp fst)))).pair snd))).to₂
  unfold cpOutcome
  exact (fst.comp (cpTraceProduct_rec (dj_rec.comp fst)
    ((stateGram_rec.comp hboard snd).to₂)
    (cpKron_rec (dq_rec.comp fst) halice hbob))).to₂

theorem cpAliceErrors_rec : Primrec cpAliceErrors := by
  unfold cpAliceErrors
  exact rangeSum_rec nx_rec ((cpMeasurementError_rec (dp_rec.comp fst) (const 8)
    ((aliceGram_rec.comp (fst.comp fst) ((snd.comp fst).pair snd)).to₂)).to₂)

theorem cpBobErrors_rec : Primrec cpBobErrors := by
  unfold cpBobErrors
  exact rangeSum_rec ny_rec ((cpMeasurementError_rec (dq_rec.comp fst) (const 2)
    ((bobGram_rec.comp (fst.comp fst) ((snd.comp fst).pair snd)).to₂)).to₂)

theorem cpNormError_rec : Primrec cpNormError := by
  have hd : Primrec₂ (fun s (i : ℕ) => stateGram s i i) :=
    (stateGram_rec.comp fst (snd.pair snd)).to₂
  have ht' : Primrec (fun s : Board => rangeCSum (dj s) (fun i => stateGram s i i)) :=
    rangeCSum_rec dj_rec hd
  have ht : Primrec (fun s : Board => cpTrace (dj s) (stateGram s)) := ht'
  have hb : Primrec (fun s : Board => cpSub (cpTrace (dj s) (stateGram s)) cpOne) :=
    cpSub_rec.comp ht (const cpOne)
  exact cpError_rec.comp hb

theorem cpScore_rec {A : Type} [Primcodable A]
    {s : A → Board} {w : A → ℕ × ℕ → RatCode} {accept : A → ℕ × ℕ × ℕ × ℕ → Bool}
    (hs : Primrec s) (hw : Primrec₂ w) (ha : Primrec₂ accept) :
    Primrec (fun p => cpScore (s p) (fun x y => w p (x,y)) (fun x y a b => accept p (x,y,a,b))) := by
  let U := (A × ℕ) × ℕ
  let V := (U × ℕ) × ℕ
  have hp : Primrec (fun q : U => q.1.1) := fst.comp fst
  have hx : Primrec (fun q : U => q.1.2) := snd.comp fst
  have hy : Primrec (fun q : U => q.2) := snd
  have ht : Primrec (fun q : V => q.1.1) := fst.comp fst
  have hab : Primrec (fun q : V => (q.1.1.1.2,q.1.1.2,q.1.2,q.2)) :=
    (hx.comp ht).pair ((hy.comp ht).pair ((snd.comp fst).pair snd))
  have hr : Primrec (fun q : V =>
      if accept q.1.1.1.1 (q.1.1.1.2,q.1.1.2,q.1.2,q.2)
      then cpOutcome (s q.1.1.1.1) q.1.1.1.2 q.1.1.2 q.1.2 q.2 else atom zeroCode) :=
    (Primrec.cond (ha.comp (hp.comp ht) hab)
      (cpOutcome_rec.comp (hs.comp (hp.comp ht)) hab) (const (atom zeroCode))).of_eq fun q => by
        cases h : accept q.1.1.1.1 (q.1.1.1.2,q.1.1.2,q.1.2,q.2) <;> simp_all
  have ha' := rangeSum_rec (const 8) ((rangeSum_rec (const 2) hr.to₂).to₂)
  unfold cpScore
  exact rangeSum_rec (nx_rec.comp hs)
    ((rangeSum_rec (ny_rec.comp (hs.comp fst))
      ((binary_rec 4).comp (atom_rec.comp (hw.comp hp (hx.pair hy))) ha').to₂).to₂)

theorem numericResidual_rec {A : Type} [Primcodable A]
    {s : A → Board} {w : A → ℕ × ℕ → RatCode} {accept : A → ℕ × ℕ × ℕ × ℕ → Bool}
    {threshold : A → RatCode}
    (hs : Primrec s) (hw : Primrec₂ w) (ha : Primrec₂ accept) (ht : Primrec threshold) :
    Primrec (fun p => numericResidual (s p) (fun x y => w p (x,y))
      (fun x y a b => accept p (x,y,a,b)) (threshold p)) := by
  unfold numericResidual
  exact (binary_rec 2).comp (cpNormError_rec.comp hs)
    ((binary_rec 2).comp (cpAliceErrors_rec.comp hs)
      ((binary_rec 2).comp (cpBobErrors_rec.comp hs)
        ((binary_rec 6).comp (const (atom zeroCode))
          ((binary_rec 2).comp (atom_rec.comp ht)
            (unary_rec.comp (const 3) (cpScore_rec hs hw ha))))))

end HaltingLCS.NativeGridFeasibility
