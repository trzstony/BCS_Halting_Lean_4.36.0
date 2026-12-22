import NativeEncodedModel
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Instantiate the binary native prefix with the pinned finite universal
TM0. The input is a binary natural-number index of a partial-recursive
program on input zero, as in the pinned universal machine's theorem. -/

namespace HaltingLCS.BinaryUniversalPrefix

open Turing Turing.MultiTapeTM ComputableInPolyTime
open Turing.PartrecToTM2
open HaltingLCS.NativeRelatorSyntax HaltingLCS.NativeEncodedModel

abbrev Tape := TM2to1.Γ' K' (fun _ : K' => Γ')
noncomputable abbrev States := (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))

def tape (flag : Bool) (a : Γ') : Tape :=
  (flag, Function.update (fun _ => none) K'.main (some a))

def tapeCode {ns : ℕ} (es : Tape ≃ Fin ns) (n : ℕ) : List ℕ :=
  (es (tape true .cons)).val :: n.bits.reverse.map (fun b =>
    (es (tape false (if b then .bit1 else .bit0))).val)

theorem tapeCode_exact {ns : ℕ} (es : Tape ≃ Fin ns) (n : ℕ) :
    tapeCode es n = (TM0.Universal.input n).map (fun a => (es a).val) := by
  simp only [tapeCode, TM0.Universal.input, TM2to1.trInit, trList, trNat_eq_map_bits,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    ← List.map_reverse]
  change _ = (tape true .cons ::
    ((n.bits.reverse.map fun b => if b then Γ'.bit1 else Γ'.bit0).map (tape false))).map
    (fun a => (es a).val)
  simp only [List.map_cons, List.map_map, Function.comp_def]

theorem tapeCode_length {ns : ℕ} (es : Tape ≃ Fin ns) (n : ℕ) :
    (tapeCode es n).length = n.size + 1 := by
  simp only [tapeCode, List.length_cons, List.length_map, List.length_reverse, Nat.size_eq_bits_len]

theorem tapeCode_polytime {ns : ℕ} (es : Tape ≃ Fin ns) :
    ComputableInPolyTime (tapeCode es) encNat (encList encNat) := by
  have hb : ComputableInPolyTime
      (fun b : Bool => (es (tape false (if b then .bit1 else .bit0))).val) encBool encNat := by
    have h : ComputableInPolyTime
        (fun b : Bool => if b then (es (tape false .bit1)).val else (es (tape false .bit0)).val)
        encBool encNat :=
      (id' (encIn := encBool)).ite (const _) (const _)
    convert h using 1
    funext b
    cases b <;> rfl
  exact (const _).cons' ((map hb).comp (bitsToList.comp (bitsReverse.comp natBits)))

noncomputable def compile {nq ns : ℕ} (eq : States ≃ Fin nq) (es : Tape ≃ Fin ns)
    (n : ℕ) : Output :=
  NativeTilingPrefix.run TM0.Universal.M₀' eq es (tapeCode es n)

theorem compile_polytime {nq ns : ℕ} (eq : States ≃ Fin nq) (es : Tape ≃ Fin ns) :
    ComputableInPolyTime (compile eq es) encNat encOutput :=
  (NativeTilingPrefix.run_polytime TM0.Universal.M₀' eq es).comp (tapeCode_polytime es)

def HasFiniteModel (x : Output) : Prop :=
  ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
    (f : GeneratorCode → R), value f x.2 ≠ 0 ∧ ∀ p ∈ x.1, value f p = 0

theorem compile_iff {nq ns : ℕ} (eq : States ≃ Fin nq) (es : Tape ≃ Fin ns) (n : ℕ) :
    ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom ↔ HasFiniteModel (compile eq es n) := by
  classical
  rw [← TM0.Universal.eval_dom_iff n, compile, tapeCode_exact]
  exact halts_iff_encoded_model TM0.Universal.M₀' eq es (TM0.Universal.input n)

theorem binary_universal_prefix :
    ∃ f : ℕ → Output, ComputableInPolyTime f encNat encOutput ∧
      ∀ n, ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom ↔ HasFiniteModel (f n) := by
  classical
  let eq := Fintype.equivFin States
  let es := Fintype.equivFin Tape
  exact ⟨compile eq es, compile_polytime eq es, compile_iff eq es⟩

end HaltingLCS.BinaryUniversalPrefix

#print axioms HaltingLCS.BinaryUniversalPrefix.tapeCode_exact
#print axioms HaltingLCS.BinaryUniversalPrefix.tapeCode_polytime
#print axioms HaltingLCS.BinaryUniversalPrefix.binary_universal_prefix
