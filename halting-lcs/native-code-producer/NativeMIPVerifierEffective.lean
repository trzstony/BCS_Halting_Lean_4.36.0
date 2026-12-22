import NativeMIPVerifierCode
import NativeTableSerializationPrimrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec

set_option autoImplicit false
set_option maxHeartbeats 200000
namespace HaltingLCS.NativeMIPVerifierCode
open Turing.MultiTapeTM ComputableInPolyTime

namespace Verifier

open NativeTableSerializationPrimrec (pair_primrec)

private theorem bits_rec : Primrec Nat.bits := by
  let hl : Primrec (fun p : Unit × List (List Bool) => p.2) := Primrec.snd
  have hlen := Primrec.list_length.comp hl
  have hget := Primrec.list_getElem?.comp hl (Primrec.nat_div2.comp hlen)
  have hcons : Primrec₂ fun (p : Unit × List (List Bool)) (tail : List Bool) =>
      p.2.length.bodd :: tail :=
    (Primrec.list_cons.comp ((Primrec.nat_bodd.comp hlen).comp Primrec.fst) Primrec.snd).to₂
  have hg : Primrec₂ fun (_ : Unit) (l : List (List Bool)) =>
      some (((l[l.length.div2]?).map fun tail => l.length.bodd :: tail).getD []) :=
    (Primrec.option_some.comp (Primrec.option_getD.comp (Primrec.option_map hget hcons)
      (Primrec.const ([] : List Bool)))).to₂
  have hr := Primrec.nat_strong_rec (fun (_ : Unit) n => n.bits) hg fun _ n => by
    rw [List.length_map,List.length_range]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · have hlt := Nat.binaryRec_decreasing hn.ne'
      rw [List.getElem?_map,List.getElem?_range hlt,Option.map_some,Option.map_some,Option.getD_some]
      have hn₂ : n.div2 = 0 → n.bodd = true := by
        intro hd
        cases hb : n.bodd
        · have he := Nat.bit_bodd_div2 n
          simp [hd,hb] at he
          omega
        · rfl
      have he := Nat.bits_append_bit n.div2 n.bodd hn₂
      rw [Nat.bit_bodd_div2] at he
      exact congrArg some he.symm
  exact (hr.comp (Primrec.const ()) Primrec.id).of_eq fun _ => rfl

theorem encNat_rec : Primrec encNat := bits_rec
theorem encSeed_rec : Primrec encSeed := pair_primrec Primrec.id encNat_rec
theorem encAccept_rec : Primrec encAccept :=
  pair_primrec encSeed_rec (pair_primrec encNat_rec encNat_rec)

private theorem ofBits_rec : Primrec ofBits := by
  have hbit : Primrec₂ fun (_ : List Bool) (p : Bool × ℕ) => Nat.bit p.1 p.2 :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).to₂.of_eq
      fun _ p => by cases p.1 <;> rfl
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hbit).of_eq fun _ => rfl

private theorem unary_comp {f : Input → ℕ} (h : ComputableInPolyTime f encBits encUnary) :
    Computable f :=
  h.isComputable.computable Computable.id Primrec.list_length.to_comp (by simp)

private theorem binary_comp {f : SeedInput → ℕ} (h : ComputableInPolyTime f encSeed encNat) :
    Computable f :=
  h.isComputable.computable encSeed_rec.to_comp ofBits_rec.to_comp (fun n => Nat.foldr_bit_bits n)

theorem seed_comp (V : Verifier) : Computable V.seedBits := unary_comp V.seed_poly
theorem question_comp (V : Verifier) : Computable V.questionBits := unary_comp V.question_poly
theorem answer_comp (V : Verifier) : Computable V.answerBits := unary_comp V.answer_poly
theorem alice_comp (V : Verifier) : Computable V.alice := binary_comp V.alice_poly
theorem bob_comp (V : Verifier) : Computable V.bob := binary_comp V.bob_poly
theorem accept_comp (V : Verifier) : Computable V.accept :=
  V.accept_poly.isComputable.computable_bool encAccept_rec.to_comp

end Verifier

/-- Generic total recursive bounded mapping for tabulating a verifier, without a
primitive-recursiveness assumption on the supplied program. -/
theorem computable_rangeMap {α β : Type} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → ℕ → β} (hn : Computable n) (hf : Computable₂ f) :
    Computable fun x => (List.range (n x)).map (f x) := by
  let g : α → ℕ × List β → List β := fun x s => f x s.1 :: s.2
  have hg : Computable₂ g :=
    (Primrec.list_cons.to_comp.comp (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  have h := Computable.nat_rec hn (Computable.const ([] : List β)) hg
  apply (Computable.list_reverse.comp h).of_eq
  intro x
  have eq (k : ℕ) :
      Nat.rec (motive := fun _ => List β) [] (fun i l => g x (i,l)) k = ((List.range k).map (f x)).reverse := by
    induction k with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ,List.map_append,List.reverse_append]
      simp [g,ih]
  change (Nat.rec (motive := fun _ => List β) [] (fun i l => g x (i,l)) (n x)).reverse = _
  simp [eq]

end HaltingLCS.NativeMIPVerifierCode
#print axioms HaltingLCS.NativeMIPVerifierCode.Verifier.accept_comp
