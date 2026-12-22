import NativeBinaryRETransport
import NativeHaltingLCSStatement

set_option autoImplicit false
namespace HaltingLCS.NativeCorollaryCommunication

open Turing.MultiTapeTM ComputableInPolyTime
open NativeTableInterpreterCodec NativeBinaryRETransport
open NativeActualRootPackets (RawInput encRaw)
open NativeHaltingLCSSpecification (halts)

theorem pack_bitLength (w : List Bool) : (encNat (pack w)).length = w.length + 1 := by
  simp [encNat_apply, pack, bits_ofBits, List.rdropWhile]

theorem re_halts_fixed_bits {P : List Bool → Prop} (hP : REPred P) :
    ∃ g : List Bool → RawInput, ∃ c : ℕ,
      ComputableInPolyTime g encBits encRaw ∧
      (∀ w, halts (g w) ↔ P w) ∧
      (∀ w, (encRaw (g w)).length = w.length + c) := by
  let Q : ℕ → Prop := fun n => ∃ w, pack w = n ∧ P w
  have hQ : REPred Q := bit_image_re hP
  have hg : Partrec (fun x => (Part.assert (Q x) fun _ => Part.some ()).map
      (fun _ : Unit => (0 : ℕ))) :=
    Partrec.map hQ (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨fun w => (Encodable.encode c, pack w),
    2 * (encNat (Encodable.encode c)).length + 2, ?_, ?_, ?_⟩
  · exact (ComputableInPolyTime.const (Encodable.encode c)).prod pack_polytime
  · intro w
    have he : Q (pack w) ↔ P w := by
      constructor
      · rintro ⟨v,hv,hpv⟩
        have hvw := congrArg unpack hv
        rw [unpack_pack,unpack_pack] at hvw
        exact hvw ▸ hpv
      · exact fun hp => ⟨w,rfl,hp⟩
    simpa [halts, Denumerable.ofNat_encode, hc, Part.assert] using he
  · intro w
    change (encPair encNat encNat (Encodable.encode c, pack w)).length = _
    rw [length_encPair]
    simp only [pack_bitLength]
    omega

end HaltingLCS.NativeCorollaryCommunication
#print axioms HaltingLCS.NativeCorollaryCommunication.re_halts_fixed_bits
