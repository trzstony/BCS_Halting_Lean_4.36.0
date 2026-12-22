module

public import Papers.LowTotalDegree.BCSHalting.BaseCertificateComputability
public import Papers.LowTotalDegree.BCSHalting.BaseMachineCheckComputability
import Mathlib.Tactic

/-! Numeric representations of the three actual certificate targets.
The old word substitution retains inverses in the free group; it does
not prematurely impose the involution relations of the quotient. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineNumericTargets

open Primrec Encodable BaseLayoutNumericCodes BaseNormalClosureCertificate
open HaltingCompiledGapOrdered BaseSolutionPresentationOrdered
open HaltingGroupWitness (Word value)
open BaseCertificateComputability (invRev_rec)

abbrev RawWord := List (ℕ × Bool)

def originalVar (i : ℕ) : ℕ := left (left (left i))

def originalGenerator (i : ℕ) : ℕ := originalVar (left i)

def pairWord {I : Type} [Encodable I] (i : I) : RawWord :=
  [(originalGenerator (left (Nat.pair (encode i) 0)), true),
    (originalGenerator (left (Nat.pair (encode i) 1)), true)]

def liftWord {I : Type} [Encodable I] (u : Word I) : RawWord :=
  u.flatMap fun i => if i.2 then FreeGroup.invRev (pairWord i.1) else pairWord i.1

def aWord : RawWord := [(originalGenerator (right 0), true)]
def jWord : RawWord := [(originalGenerator (right 1), true)]
def tWord : RawWord := [(originalVar (tag 7 0), true)]
def JWord : RawWord := [(right 0, true)]

def markerTarget {I : Type} [Encodable I] (W : Word I) : RawWord :=
  let w := liftWord W
  jWord ++ FreeGroup.invRev (w ++ aWord ++ FreeGroup.invRev w ++ FreeGroup.invRev aWord)

def flipTarget : RawWord :=
  tWord ++ jWord ++ FreeGroup.invRev tWord ++ FreeGroup.invRev (JWord ++ jWord)

theorem originalGenerator_rec : Primrec originalGenerator :=
  left_rec.comp (left_rec.comp (left_rec.comp left_rec))

theorem pairWord_rec {I : Type} [Primcodable I] : Primrec (pairWord (I := I)) := by
  have h (b : ℕ) : Primrec fun i : I =>
      (originalGenerator (left (Nat.pair (encode i) b)), true) :=
    (originalGenerator_rec.comp (left_rec.comp (Primrec₂.natPair.comp
      Primrec.encode (const b)))).pair (const true)
  exact list_cons.comp (h 0) (list_cons.comp (h 1) (const []))

theorem liftWord_rec {I : Type} [Primcodable I] : Primrec (liftWord (I := I)) :=
  list_flatMap .id <|
    (Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true))
      (invRev_rec.comp (pairWord_rec.comp (fst.comp snd)))
      (pairWord_rec.comp (fst.comp snd))).to₂

section Exact

variable {I K : Type} [Encodable I] [Encodable K]
    (R : K → Word I) (W : Word I)

theorem pairWord_exact (i : I) :
    FreeGroup.mk (pairWord i) = FreeGroup.map encode (oldHom R W (FreeGroup.of i)) := by
  rw [oldHom, FreeGroup.lift_apply_of, map_mul]
  rfl

theorem liftWord_exact (u : Word I) :
    FreeGroup.mk (liftWord u) = FreeGroup.map encode (oldHom R W (asFree u)) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i, b⟩ := a
    change FreeGroup.mk ((if b then FreeGroup.invRev (pairWord i) else pairWord i) ++ liftWord u)
      = FreeGroup.map encode (oldHom R W (asFree ((i, b) :: u)))
    rw [← FreeGroup.mul_mk, ih]
    unfold asFree
    rw [HaltingGroupWitness.value_cons, map_mul, map_mul]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_inv,
      ← FreeGroup.inv_mk] <;> rw [pairWord_exact R W i]

theorem markerTarget_exact :
    FreeGroup.mk (markerTarget W) = FreeGroup.map encode
      (onVar R W (.x (HaltingGroupWitness.j I)) *
        (markerComm (oldHom R W (asFree W)) (onVar R W (.x (HaltingGroupWitness.a I))))⁻¹) := by
  unfold markerTarget markerComm
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv]
  rw [liftWord_exact R W W]
  rfl

theorem flipTarget_exact :
    FreeGroup.mk flipTarget = FreeGroup.map encode
      (markerFlip (onVar R W .t) (onVar R W (.x (HaltingGroupWitness.j I))) *
        (J (CV R W) * onVar R W (.x (HaltingGroupWitness.j I)))⁻¹) := by
  unfold flipTarget markerFlip
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv]
  rfl

end Exact

end Papers.LowTotalDegree.BCSHalting.BaseMachineNumericTargets
