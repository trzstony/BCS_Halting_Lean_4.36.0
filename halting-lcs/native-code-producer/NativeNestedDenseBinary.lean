import NativeNestedDenseNames

/-! Convert an arbitrary wire address to a unary list position only
after clipping to the actual slot list length. The auxiliary branch
continues to use the original binary address. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
namespace HaltingLCS.NativeNestedDenseBinary
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Input := NativeNestedDenseNames.Input
def encInput : Input ↪ List Bool := encPair NativeNestedDenseNames.encVisible encNat

def capped (x : Input) : ℕ := min x.2 x.1.2.2.length

theorem capped_polytime : ComputableInPolyTime capped encInput encUnary := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  have hn := (length_list encNat).comp h.fst'.snd'.snd'
  have hb := unary_to_binary.comp hn
  have hx : ComputableInPolyTime capped encInput encNat := by
    unfold capped
    refine ((binary_lt' h.snd' hb).ite h.snd' hb).of_enc_eq ?_
    intro x
    simp only [Function.comp_def,id_eq,decide_eq_true_eq]
    by_cases hh : x.2 < x.1.2.2.length
    · rw [ite_eq_left hh,min_eq_left hh.le]
    · rw [ite_eq_right hh,min_eq_right (by omega)]
  exact binary_to_unary_bounded hx hn (fun _ => min_le_right ..)

theorem wired_polytime :
    ComputableInPolyTime NativeNestedDenseNames.wired encInput encNat := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  have hs := h.fst'.snd'.snd'
  have hn := unary_to_binary.comp ((length_list encNat).comp hs)
  have hp := listGetDWithInput hs capped_polytime 0
  have ho := NativeNestedDenseNames.offset_polytime.comp (h.fst'.fst'.fst'.prod h.fst'.snd'.fst')
  have hw := (binary_lt' h.snd' hn).ite hp
    (binary_add' h.fst'.fst'.snd' (binary_add' ho (binary_sub' h.snd' hn)))
  apply hw.of_enc_eq
  intro x
  congr 1
  symm
  change (if decide (x.2 < x.1.2.2.length) = true then
      x.1.2.2.getD (min x.2 x.1.2.2.length) 0 else
        x.1.1.2 + (NativeNestedDenseNames.offset x.1.1.1 x.1.2.1 +
          (x.2-x.1.2.2.length))) = NativeNestedDenseNames.wired x
  unfold NativeNestedDenseNames.wired
  simp only [decide_eq_true_eq]
  by_cases hh : x.2 < x.1.2.2.length
  · simp [hh,min_eq_left hh.le]
  · simp [hh]

end HaltingLCS.NativeNestedDenseBinary

#print axioms HaltingLCS.NativeNestedDenseBinary.wired_polytime
