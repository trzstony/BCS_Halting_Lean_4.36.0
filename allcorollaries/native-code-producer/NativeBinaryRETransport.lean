import Mathlib.Computability.RE
import NativeTableSerializationPrimrec

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace HaltingLCS.NativeBinaryRETransport

open Turing.MultiTapeTM ComputableInPolyTime
open NativeTableInterpreterCodec (pack unpack_pack pack_polytime)
open NativeTableSerializationPrimrec (pack_primrec)

private def findBits (n i : ℕ) : Option (List Bool) :=
  (Encodable.decode (α := List Bool) i).bind fun w =>
    if pack w = n then some w else none

private theorem findBits_primrec : Primrec₂ findBits := by
  have hv : Primrec (fun p : ℕ × ℕ => Encodable.decode (α := List Bool) p.2) :=
    Primrec.decode.comp Primrec.snd
  refine (Primrec.option_bind hv (g := fun p w => if pack w = p.1 then some w else none) ?_).to₂
  exact (Primrec.ite (Primrec.eq.comp (pack_primrec.comp Primrec.snd)
    (Primrec.fst.comp Primrec.fst)) (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂

private theorem findBits_sound {n i : ℕ} {w : List Bool}
    (h : w ∈ findBits n i) : pack w = n := by
  unfold findBits at h
  cases hd : (Encodable.decode (α := List Bool) i) with
  | none => simp [hd] at h
  | some x =>
    by_cases he : pack x = n
    · have hw : x = w := by simpa [hd,he] using h
      exact hw ▸ he
    · simp [hd,he] at h

theorem bit_image_re {P : List Bool → Prop} (hP : REPred P) :
    REPred (fun n => ∃ w, pack w = n ∧ P w) := by
  let inv : ℕ →. List Bool := fun n => Nat.rfindOpt (findBits n)
  have hi : Partrec inv := Partrec.rfindOpt findBits_primrec.to_comp
  have h := hi.bind (hP.comp Computable.snd).to₂
  refine h.dom_re.of_eq fun n => ?_
  change ((inv n).bind (fun w => Part.assert (P w) fun _ => Part.some ())).Dom ↔ _
  constructor
  · intro hDom
    obtain ⟨hd, hp⟩ := hDom
    obtain ⟨i, hi⟩ := Nat.rfindOpt_spec (Part.get_mem hd)
    exact ⟨_, findBits_sound hi, hp.1⟩
  · rintro ⟨w,hw,hp⟩
    have ex : (inv n).Dom := by
      refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode w,w,?_⟩
      simp [findBits,Encodable.encodek,hw]
    refine ⟨ex,?_⟩
    obtain ⟨i, hi⟩ := Nat.rfindOpt_spec (Part.get_mem ex)
    have hh : pack ((inv n).get ex) = n := findBits_sound hi
    have he := congrArg NativeTableInterpreterCodec.unpack (hh.trans hw.symm)
    rw [unpack_pack,unpack_pack] at he
    exact ⟨he.symm ▸ hp, trivial⟩

end HaltingLCS.NativeBinaryRETransport
#print axioms HaltingLCS.NativeBinaryRETransport.bit_image_re
