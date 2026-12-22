import NativeIndexedDataEncoding
import NativeGridLiteralNumericGame
import VidickGameValueBridge
import SupportedQuestionTransport
import Papers.LowTotalDegree.BCSHalting.TaggedVerifierValue

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeGridFeasibility.LiteralWire.IndexedData
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingGameValue (GameData)
open scoped BigOperators
noncomputable section

def paddedSmall (L : List Row) :
    Game (Fin ((data L).nX + 1)) (Fin ((data L).nX + 1)) (Fin 8) (Fin 2) where
  questionWeight := (data L).game.μ
  weight_nonneg := (data L).game.μ_nonneg
  weight_normalized := (data L).game.μ_sum_one
  predicate x y a b := (data L).game.D x y a (bEmb b)

theorem value_eq (L : List Row) (hL : 0 < L.length) :
    MIPRE.quantumValue (data L).game = entangledValue (numericGame L hL) := by
  let P : Game (Fin ((data L).nX + 1)) (Fin ((data L).nX + 1)) (Fin 8) (Fin 8) :=
    ⟨(data L).game.μ,(data L).game.μ_nonneg,(data L).game.μ_sum_one,(data L).game.D⟩
  trans entangledValue P
  · exact VidickGameValueBridge.value_eq P
  trans entangledValue (paddedSmall L)
  · refine TaggedVerifierValue.padded_value (paddedSmall L) P (Function.Embedding.refl _) bEmb
      rfl (fun _ _ _ _ => rfl) ?_
    intro x y a b hp
    refine ⟨⟨a,rfl⟩,?_⟩
    change (data L).game.D x y a b = true at hp
    rw [GameData.game_D] at hp
    split at hp
    · contradiction
    · have hh := (acc_mem L x y a b).mp (of_decide_eq_true hp)
      obtain ⟨_,_,_,_,_,_,_,hb,_⟩ := hh
      exact ⟨⟨b,hb⟩,Fin.ext rfl⟩
  let _ : Nonempty (Fin L.length) := ⟨⟨0,hL⟩⟩
  let _ : Nonempty (Fin (bound L)) := ⟨⟨0,by unfold bound; omega⟩⟩
  apply HaltingLCS.SupportedQuestionTransport.value_eq_of_zero_extension
    (paddedSmall L) (numericGame L hL) (xEmb L) (yEmb L)
  · intro x y
    change (data L).game.μ (xEmb L x) (yEmb L y) = _
    rw [GameData.game_μ,show (data L).totalWeight = 3*L.length from total_weight L,
      ite_eq_right (by omega)]
    rw [show (data L).questionWeight (xEmb L x) (yEmb L y) =
      countAt (getRow L x) y from weight_active L x.isLt y.isLt]
    rw [← weight_eq L hL 0 0]
    unfold weight PrimitiveGaussianCodes.ratValue PrimitiveGaussianCodes.denominator
    have he : 3*L.length - 1 + 1 = 3*L.length := by omega
    simp [he]
  · exact fun x y a b => (game_D_tagged L x y a b).trans (predicate_eq L hL 0 0 x y a b).symm
  · intro x y hout
    have ht : (data L).totalWeight = 3*L.length := total_weight L
    have hz : (data L).questionWeight x y = 0 := outside_vanish L x y hout
    simp [paddedSmall,GameData.game_μ,ht,hz,show 3*L.length ≠ 0 by omega]


end
end HaltingLCS.NativeGridFeasibility.LiteralWire.IndexedData

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.IndexedData.value_eq
