import NativeMIPVerifierCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Algebra.BigOperators.Fin

/-! Fixed k-fold independent repetition of an actual polynomial-time
one-round verifier. All coordinates share the same base verifier and input;
seed, question and answer tuples use the same little-endian fixed-width codec.
It is unnecessary to compute k from the input. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeMIPRepeatedCodec
open Turing.MultiTapeTM ComputableInPolyTime
open NativeMIPVerifierCode
open scoped BigOperators

def digit (b i n : ℕ) : ℕ := (n / b^i) % b
def pack (b k : ℕ) (f : Fin k → ℕ) : ℕ := ∑ j : Fin k, f j * b^j.val

theorem digit_lt {b : ℕ} (hb : 0 < b) (i n : ℕ) : digit b i n < b :=
  Nat.mod_lt _ hb

theorem pack_lt {b k : ℕ} (f : Fin k → ℕ) (hf : ∀ i, f i < b) :
    pack b k f < b^k := by
  let x : Fin k → Fin b := fun i => ⟨f i,hf i⟩
  exact (finFunctionFinEquiv x).isLt

def unpackFin {b k : ℕ} (n : Fin (b^k)) : Fin k → Fin b :=
  finFunctionFinEquiv.symm n

theorem unpackFin_val {b k : ℕ} (n : Fin (b^k)) (i : Fin k) :
    (unpackFin n i).val = digit b i.val n.val := rfl

theorem packFin_val {b k : ℕ} (f : Fin k → Fin b) :
    (finFunctionFinEquiv f).val = pack b k (fun i => (f i).val) := rfl

private theorem digit_poly {T : Type} {e : T ↪ List Bool} {f n : T → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hn : ComputableInPolyTime n e encNat) (i : ℕ) :
    ComputableInPolyTime (fun p => digit (f p) i (n p)) e encNat :=
  binary_mod' (binary_div' hn (binary_pow' hf (const i))) hf

private theorem pack_nil {b : ℕ} (f : Fin 0 → ℕ) : pack b 0 f = 0 := by
  simp [pack]

private theorem pack_succ {b k : ℕ} (f : Fin (k+1) → ℕ) :
    pack b (k+1) f = f 0 + b * pack b k (fun i => f i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ']
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem pack_poly {T : Type} {e : T ↪ List Bool} {b : T → ℕ}
    (hb : ComputableInPolyTime b e encNat) (k : ℕ) {f : T → Fin k → ℕ}
    (hf : ∀ i, ComputableInPolyTime (fun x => f x i) e encNat) :
    ComputableInPolyTime (fun x => pack (b x) k (f x)) e encNat := by
  induction k with
  | zero =>
    have he : (fun x => pack (b x) 0 (f x)) = fun _ => 0 := funext fun x => pack_nil (f x)
    rw [he]
    exact const 0
  | succ k ih =>
    have he : (fun x => pack (b x) (k+1) (f x)) =
        fun x => f x 0 + b x * pack (b x) k (fun i => f x i.succ) :=
      funext fun x => pack_succ (f x)
    rw [he]
    exact binary_add' (hf 0) (binary_mul' hb (ih (fun i => hf i.succ)))

def seedAt (V : Verifier) (z : SeedInput) (i : ℕ) : ℕ :=
  digit (2 ^ V.seedBits z.1) i z.2

theorem seedAt_poly (V : Verifier) (i : ℕ) :
    ComputableInPolyTime (fun z => seedAt V z i) encSeed encNat :=
  digit_poly (binary_pow' (const 2) (V.seed_poly.comp (fst encBits encNat))) (snd encBits encNat) i

def alice (V : Verifier) (k : ℕ) (z : SeedInput) : ℕ :=
  pack (2 ^ V.questionBits z.1) k (fun i => V.alice (z.1,seedAt V z i.val))

def bob (V : Verifier) (k : ℕ) (z : SeedInput) : ℕ :=
  pack (2 ^ V.questionBits z.1) k (fun i => V.bob (z.1,seedAt V z i.val))

theorem alice_poly (V : Verifier) (k : ℕ) : ComputableInPolyTime (alice V k) encSeed encNat :=
  pack_poly (binary_pow' (const 2) (V.question_poly.comp (fst encBits encNat))) k
    (fun i => V.alice_poly.comp ((fst encBits encNat).prod (seedAt_poly V i.val)))

theorem bob_poly (V : Verifier) (k : ℕ) : ComputableInPolyTime (bob V k) encSeed encNat :=
  pack_poly (binary_pow' (const 2) (V.question_poly.comp (fst encBits encNat))) k
    (fun i => V.bob_poly.comp ((fst encBits encNat).prod (seedAt_poly V i.val)))

def acceptAt (V : Verifier) (z : SeedInput × Answers) (i : ℕ) : Bool :=
  let B := 2 ^ V.answerBits z.1.1
  V.accept ((z.1.1,seedAt V z.1 i),digit B i z.2.1,digit B i z.2.2)

theorem acceptAt_poly (V : Verifier) (i : ℕ) :
    ComputableInPolyTime (fun z => acceptAt V z i) encAccept encBool := by
  have hs := fst encSeed (encPair encNat encNat)
  have ha := snd encSeed (encPair encNat encNat)
  have hx := (fst encBits encNat).comp hs
  have h := binary_pow' (const 2) (V.answer_poly.comp hx)
  exact V.accept_poly.comp
    ((hx.prod ((seedAt_poly V i).comp hs)).prod
      ((digit_poly h ha.fst' i).prod (digit_poly h ha.snd' i)))

def accept (V : Verifier) (k : ℕ) (z : SeedInput × Answers) : Bool :=
  (List.finRange k).all fun i => acceptAt V z i.val

theorem accept_poly (V : Verifier) (k : ℕ) :
    ComputableInPolyTime (accept V k) encAccept encBool :=
  allConst (List.finRange k) (fun i _ => acceptAt_poly V i.val)

theorem accept_iff (V : Verifier) (k : ℕ) (z : SeedInput × Answers) :
    accept V k z = true ↔ ∀ i : Fin k, acceptAt V z i.val = true := by
  simp [accept,List.all_eq_true]

def repeatVerifier (V : Verifier) (k : ℕ) : Verifier where
  seedBits := fun x => V.seedBits x * k
  questionBits := fun x => V.questionBits x * k
  answerBits := fun x => V.answerBits x * k
  alice := alice V k
  bob := bob V k
  accept := accept V k
  seed_poly := unary_mul' V.seed_poly (const k)
  question_poly := unary_mul' V.question_poly (const k)
  answer_poly := unary_mul' V.answer_poly (const k)
  alice_poly := alice_poly V k
  bob_poly := bob_poly V k
  accept_poly := accept_poly V k
  alice_lt := by
    intro x n _
    rw [pow_mul]
    exact pack_lt _ (fun i => V.alice_lt x _ (digit_lt (by positivity) i.val n))
  bob_lt := by
    intro x n _
    rw [pow_mul]
    exact pack_lt _ (fun i => V.bob_lt x _ (digit_lt (by positivity) i.val n))

/-- Each valid repeated seed is uniquely the independent tuple of base seeds.
The uniform law on the repeated seed indices is therefore the product law. -/
def seedEquiv (V : Verifier) (k : ℕ) (x : Input) :
    Fin (2 ^ (repeatVerifier V k).seedBits x) ≃ (Fin k → Fin (2 ^ V.seedBits x)) :=
  (finCongr (pow_mul 2 (V.seedBits x) k)).trans finFunctionFinEquiv.symm

theorem seedEquiv_val (V : Verifier) (k : ℕ) (x : Input)
    (i : Fin (2 ^ (repeatVerifier V k).seedBits x)) (j : Fin k) :
    (seedEquiv V k x i j).val = seedAt V (x,i.val) j.val := rfl

end HaltingLCS.NativeMIPRepeatedCodec
#print axioms HaltingLCS.NativeMIPRepeatedCodec.repeatVerifier
#print axioms HaltingLCS.NativeMIPRepeatedCodec.seedEquiv_val
