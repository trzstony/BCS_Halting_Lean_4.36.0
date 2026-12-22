import NativeIndexedDataWeights
import MIPRE.Foundations.ValueApprox.RE

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeGridFeasibility.LiteralWire.IndexedData
open HaltingGameValue (GameData)
noncomputable section
@[reducible] def data (L : List Row) : GameData := ⟨nX L,7,weightList L,acceptList L⟩

theorem data_rec : Primrec data :=
  (Primrec.of_equiv_symm (e := GameData.equivTuple)).comp
    (nX_rec.pair ((Primrec.const 7).pair (weightList_rec.pair acceptList_rec)))

def bEmb : Fin 2 ↪ Fin 8 := ⟨fun b => ⟨b,by have h := b.isLt; omega⟩,fun b c h => Fin.ext (congrArg (fun z : Fin 8 => z.val) h)⟩

theorem game_D_tagged (L : List Row) (x : Fin L.length) (y : Fin (bound L))
    (a : Fin 8) (b : Fin 2) :
    (data L).game.D (xEmb L x) (yEmb L y) a (bEmb b) =
      payoff (L,0,0) (x,y,a,b) := by
  rw [GameData.game_D]
  have hneq : xEmb L x ≠ yEmb L y := fun h => xTag_ne_yTag _ _ (congrArg Fin.val h)
  rw [ite_eq_right (fun h => hneq h.1)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,acc_mem]
  constructor
  · rintro ⟨i,_,j,_,hx,hy,_,_,hp⟩
    rw [show i = x.val from xTag_injective hx.symm,show j = y.val from yTag_injective hy.symm] at hp
    exact hp
  · intro h
    exact ⟨x,x.isLt,y,y.isLt,rfl,rfl,a.isLt,b.isLt,h⟩

def indexedAccepts (L : List Row) : Prop :=
  (19 : ℝ) / 20 < MIPRE.quantumValue (data L).game

theorem indexedAccepts_re : REPred indexedAccepts := by
  have h := Partrec.comp MIPRE.ValueApprox.rePred_lt_quantumValue
    (data_rec.to_comp.pair (Computable.const ((19,20) : ℕ × ℕ)))
  simpa only [indexedAccepts,REPred,Nat.cast_ofNat] using h

end
end HaltingLCS.NativeGridFeasibility.LiteralWire.IndexedData

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.IndexedData.indexedAccepts_re
