module

public import Papers.LowTotalDegree.TupleNativeMIPREPolyTime
public import Papers.LowTotalDegree.TupleNativeMIPRECircuitRead
public import Papers.LowTotalDegree.TupleNativeSeededQuestions
import Mathlib.Tactic

/-! Compose the original serialized source descriptor with the native binary clause
program API. For a selected fixed-width source, validity and wire arity are checked
on exactly its original question words. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM MIPRE.Cost MIPRE.SAT

variable {A : Type} [SizedEncoding A]

abbrev NativeMIPREWireCircuitInput := (ℕ × List Bool) × (List Bool × List Bool)

def nativeMIPREWireCircuitInputEncoding : NativeMIPREWireCircuitInput ↪ List Bool :=
  encPair (encPair encUnary encBits) (encPair encBits encBits)

noncomputable def nativeMIPREWireCircuitUniform
    (F : PolyTimeFun (A × List Bool × List Bool) Circuit)
    (p : NativeMIPREWireCircuitInput) : Option (ℕ × List NativeRawClauseGate) :=
  let wire := nativeSourceDescInput (p.1.2, p.2)
  (nativeMIPREPolyTimeRun F.code F.timeBound wire).elim none
    (fun b => nativeSourceCircuitRead (p.1.1, b))

/-- The native certificate is uniform in the serialized public header and cap,
as well as in both question words. Its polynomial is independent of all four
inputs; only the fixed cited compiler is specialized. -/
theorem nativeMIPREWireCircuitUniform_polytime
    (F : PolyTimeFun (A × List Bool × List Bool) Circuit) :
    ComputableInPolyTime (nativeMIPREWireCircuitUniform F) nativeMIPREWireCircuitInputEncoding
      (encOption nativeSourceCircuitReadEncoding) := by
  have harg : ComputableInPolyTime (fun p : NativeMIPREWireCircuitInput => (p.1.2, p.2))
      nativeMIPREWireCircuitInputEncoding (encPair encBits (encPair encBits encBits)) := by
    unfold nativeMIPREWireCircuitInputEncoding
    fun_prop
  have hr := (nativeMIPREPolyTimeRun_polytime F.code F.timeBound).comp
    (nativeSourceDescInput_polytime.comp harg)
  have hp : ComputableInPolyTime (fun p : NativeMIPREWireCircuitInput × List Bool => (p.1.1.1, p.2))
      (encPair nativeMIPREWireCircuitInputEncoding encBits) (encPair encUnary encBits) := by
    unfold nativeMIPREWireCircuitInputEncoding
    fun_prop
  exact hr.optionElimWithInput (.const none) (nativeSourceCircuitRead_polytime.comp hp)

noncomputable def nativeMIPREWireCircuit (F : PolyTimeFun (A × List Bool × List Bool) Circuit)
    (p : A) (cap : ℕ) (words : List Bool × List Bool) : Option (ℕ × List NativeRawClauseGate) :=
  let wire := nativeSourceDescInput ((encode p).toBits, words)
  (nativeMIPREPolyTimeRun F.code F.timeBound wire).elim none
    (fun b => nativeSourceCircuitRead (cap, b))

theorem nativeMIPREWireCircuit_polytime (F : PolyTimeFun (A × List Bool × List Bool) Circuit)
    (p : A) (cap : ℕ) :
    ComputableInPolyTime (nativeMIPREWireCircuit F p cap) (encPair encBits encBits)
      (encOption nativeSourceCircuitReadEncoding) := by
  let enc := encPair encBits encBits
  have hw := nativeSourceDescInput_polytime.comp
    ((ComputableInPolyTime.const (encIn := enc) (encode p).toBits).prod
      (ComputableInPolyTime.id' (encIn := enc)))
  have hr := (nativeMIPREPolyTimeRun_polytime F.code F.timeBound).comp hw
  have hp : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => (cap, q.2))
      (encPair enc encBits) (encPair encUnary encBits) := by unfold enc; fun_prop
  exact hr.optionElimWithInput (.const none) (nativeSourceCircuitRead_polytime.comp hp)

theorem nativeMIPREWireCircuit_exact (F : PolyTimeFun (A × List Bool × List Bool) Circuit)
    (p : A) (x y : List Bool) {cap : ℕ} (hw : (F (p, x, y)).WellFormed)
    (hi : (F (p, x, y)).inputs ≤ cap) (hg : (F (p, x, y)).size ≤ cap) :
    nativeMIPREWireCircuit F p cap (x, y) =
      some ((F (p, x, y)).inputs, mipreNativeGates (F (p, x, y))) := by
  rw [nativeMIPREWireCircuit, nativeSourceDescInput_mipre, nativeMIPREPolyTimeFun_exact,
    Option.elim_some, nativeSourceCircuitRead_mipre_exact _ hw hi hg]

noncomputable def nativeMIPREWireGates (F : PolyTimeFun (A × List Bool × List Bool) Circuit)
    (p : A) (cap : ℕ) (words : List Bool × List Bool) : List NativeRawClauseGate :=
  (nativeMIPREWireCircuit F p cap words).elim [] Prod.snd

theorem nativeMIPREWireGates_polytime (F : PolyTimeFun (A × List Bool × List Bool) Circuit)
    (p : A) (cap : ℕ) :
    ComputableInPolyTime (nativeMIPREWireGates F p cap) (encPair encBits encBits)
      (encList nativeRawClauseGateEncoding) := by
  unfold nativeMIPREWireGates
  exact (nativeMIPREWireCircuit_polytime F p cap).optionElimWithInput (.const []) (by
    unfold nativeSourceCircuitReadEncoding
    fun_prop)

variable {m : Fin 5 → ℕ} {s k : ℕ} {X Y : Type}

local notation "N" => clauseInputCount m

def nativeMIPRESourcePacket (W : BinaryDrawSource m s k X Y)
    (el : X → List (ZMod 2)) (er : Y → List (ZMod 2)) (u : BinaryWord (Fin k)) :
    List Bool × List Bool :=
  (nativeBoolPacket (el (W.left u).1), nativeBoolPacket (er (W.right u).1))

/-- Instantiate the valid native clause program on the exact source domain. The
source circuit equality is the standard ordered-circuit lowering equality;
no separately assumed native constructor is needed. -/
noncomputable def nativeMIPREValidClauseProgram
    (W : BinaryDrawSource m s k X Y) (el : X → List (ZMod 2)) (er : Y → List (ZMod 2))
    (S : NativeSourceQuestions W el er) (F : PolyTimeFun (A × List Bool × List Bool) Circuit)
    (p : A) (hs : 0 < s)
    (hw : ∀ u, (F (p, nativeMIPRESourcePacket W el er u)).WellFormed)
    (hi : ∀ u, (F (p, nativeMIPRESourcePacket W el er u)).inputs = N)
    (hg : ∀ u, 0 < (F (p, nativeMIPRESourcePacket W el er u)).size ∧
      (F (p, nativeMIPRESourcePacket W el er u)).size ≤ s)
    (hW : ∀ u, (W.circuit u).1 =
      ((RawClauseGate.compile (mipreRawGates (F (p, nativeMIPRESourcePacket W el er u)))
        N s hs).toCheck (by unfold clauseInputCount; omega))) :
    NativeValidClauseProgram W := by
  let cap := max N s
  let gs := fun u => mipreRawGates (F (p, nativeMIPRESourcePacket W el er u))
  let gen := fun w => nativeMIPREWireGates F p cap (S.left w, S.right w)
  have ht : ComputableInPolyTime gen encBits (encList nativeRawClauseGateEncoding) :=
    (nativeMIPREWireGates_polytime F p cap).comp (S.left_time.prod S.right_time)
  apply nativeValidClauseProgram_of_raw W hs gs gen ht _ _ hW
  · intro u
    have he := nativeMIPREWireCircuit_exact F p (nativeMIPRESourcePacket W el er u).1
      (nativeMIPRESourcePacket W el er u).2 (cap := cap) (hw u) (by
        rw [hi u]
        exact le_max_left _ _) ((hg u).2.trans (le_max_right _ _))
    unfold gen nativeMIPREWireGates
    rw [S.left_exact, S.right_exact]
    change (nativeMIPREWireCircuit F p cap (nativeMIPRESourcePacket W el er u)).elim [] Prod.snd = _
    rw [he, Option.elim_some]
    rfl
  · intro u
    refine ⟨?_, ?_, ?_⟩
    · exact (mipreRawGates_length _).symm ▸ (hg u).1
    · exact (mipreRawGates_length _).symm ▸ (hg u).2
    · rw [← hi u]
      exact mipreRawGates_valid _ (hw u)

end Papers.LowTotalDegree.Tuple
