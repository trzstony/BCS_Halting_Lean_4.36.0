module

public import VidickUniversalEndpoint
public import VidickWirePromise
public import VidickPerfectTransport
import Mathlib.Tactic

/-! The actual numeric positive-row promise problem has the checked
RE upper bound and computable many-one reduction, conditional only on
the word-level ambient reconstruction for the fixed universal machine. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.VidickWirePromiseCompleteness

open QuantumParallelRepetition
open VerifierWireFormat RationalVerifierCode RationalComparisonRows
open VidickWirePromise VidickPerfectTransport
open PrecisionUniformFromRankModel PrecisionVerifierEndpoint
open UniversalTM0Pipeline (Program)
open UniversalTM0TapeComputability (programTape)
open UniversalFiniteTM0 (machine)
open UniversalComputableVerifierEndpoint UniversalTaggedWireInput
open TaggedRawVerifierWeights (EncodedRow decode)
open MatrixMachineBase MatrixMachineVerifier MatrixMachineGap PrecisionMachineChecks
open BaseToRevisedVerifier Turing

def WireReduction {α : Type} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ emit : α → List EncodedRow, Computable emit ∧ ∀ x : α,
    ∃ h : ValidWire (emit x),
      (p x → Perfect (ThreeVariableVerifierCore.game (sampler (canonical (emit x) h)))) ∧
      (¬ p x → entangledValue (ThreeVariableVerifierCore.game (sampler (canonical (emit x) h)))
        ≤ 914 / 1000)

section Cases

variable {F X V : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V] {q : ℕ}

set_option maxSynthPendingDepth 38 in
set_option synthInstance.maxSize 1500 in
set_option maxHeartbeats 800000 in
-- Move attainment and the value through the same exact numeric table.
theorem canonical_cases (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (yes : Prop)
    (S₀ : ExactVerifier e T D C g hC hg yes) (L : List EncodedRow)
    (hL : L.map decode = PrecisionVerifierEndpoint.rows e T D C g hC hg)
    (hN : ∀ r ∈ L, r.2.2.1 ≤ r.2.1) :
    ∃ h : ValidWire L,
      (yes → Perfect (ThreeVariableVerifierCore.game (sampler (canonical L h)))) ∧
      (¬ yes → entangledValue (ThreeVariableVerifierCore.game (sampler (canonical L h)))
        ≤ 914 / 1000) := by
  classical
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let R := FixedWireLink.repeated D C g
  let : Nonempty (ThreeVariableVerifierCore.Variable (F := F) R) :=
    ⟨ThreeVariableVerifierCore.left R (fun _ => Classical.choice inferInstance)
      0 0 ⟨1, one_ne_zero⟩⟩
  let Q := SerializedRevisedVerifier.code e T R (repeatedWidth D) (copyCount_pos C g hC hg)
  have hRows : L.map decode = PositiveVerifierWire.support (serialize Q) := hL
  have hGood := S₀.1
  rw [← hL] at hGood
  let hw : ValidWire L :=
    ⟨fun r hr => (hGood.1 _ (List.mem_map_of_mem hr)).2,
      fun r hr => (hGood.1 _ (List.mem_map_of_mem hr)).1, hGood.2⟩
  refine ⟨hw, ?_, ?_⟩
  · intro hYes
    exact (serialized_perfect_iff (canonical L hw) L
      (positive_serialize_canonical L hw) hN).mpr
      ((serialized_perfect_iff Q L hRows hN).mp (S₀.2.2.1 hYes))
  · intro hNo
    exact (VidickWirePromise.value_eq L hw).symm.trans_le
      ((VidickSerializedValue.value_eq Q L hRows hN).trans_le (S₀.2.2.2.1 hNo))

end Cases

set_option maxSynthPendingDepth 38 in
set_option synthInstance.maxSize 1500 in
set_option maxHeartbeats 1300000 in
-- Interpret exactly the positive ordered wire rows emitted for the universal tape.
theorem halt_reduction {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}
    (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) (H : UniversalOutputSpec e T n k hk C hC) :
    WireReduction (fun p : Program => (p.eval 0).Dom) := by
  classical
  obtain ⟨emit, hEmit, hExact⟩ := computable_tagged_input e T n k hk C hC H
  refine ⟨emit, hEmit, ?_⟩
  intro p
  let u := programTape p
  let h := EJPrecisionBounds.bounds n
  let c := checks n k hk h machine u
  let D := layout (n + 1) c machine u
  let g := machineGap (n + 1) c machine u (machineOutput n k hk h machine u).2
  let hg := machineGap_pos (n + 1) c machine u (tolerance_pos n k hk h machine u)
  let := variableOrder (n + 1) c machine u
  obtain ⟨hRows, hNum, hDom⟩ := hExact p
  have hSpec : ExactVerifier e T D C g hC hg ((TM0.eval machine u).Dom) := H.1 u
  obtain ⟨hValid, hy, hn⟩ := canonical_cases e T D C g hC hg _ hSpec (emit p) hRows hNum
  exact ⟨hValid, fun hp => hy (hDom.mpr hp), fun hp => hn (fun hh => hp (hDom.mp hh))⟩

/-- Fix the input into a code for an r.e. predicate (Mathlib s-m-n).
The resulting program halts on tape zero just on that input. -/
theorem re_pred_to_halt {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ emit : α → Program, Computable emit ∧ ∀ x, ((emit x).eval 0).Dom ↔ p x := by
  have hF : Nat.Partrec fun m : ℕ =>
      Part.bind (↑(Encodable.decode (α := α) m.unpair.1)) fun x =>
        (Part.assert (p x) fun _ => Part.some ()).map Encodable.encode := by
    have hk : Partrec fun m : ℕ => Part.bind (↑(Encodable.decode (α := α) m.unpair.1))
        fun x => (Part.assert (p x) fun _ => Part.some ()).map Encodable.encode :=
      (Partrec.nat_iff.2 hp).comp (Primrec.fst.comp Primrec.unpair).to_comp
    exact Partrec.nat_iff.1 hk
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hF
  refine ⟨fun x => Nat.Partrec.Code.curry c (Encodable.encode x),
    Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.encode, ?_⟩
  intro x
  rw [Nat.Partrec.Code.eval_curry, hc]
  simp [Part.assert]

theorem WireReduction.comp_halt {α : Type} [Primcodable α] {p : α → Prop}
    (hp : REPred p) (h : WireReduction (fun k : Program => (k.eval 0).Dom)) :
    WireReduction p := by
  obtain ⟨r, hr, hDom⟩ := re_pred_to_halt hp
  obtain ⟨emit, hEmit, hOut⟩ := h
  refine ⟨fun x => emit (r x), hEmit.comp hr, fun x => ?_⟩
  obtain ⟨hValid, hYes, hNo⟩ := hOut (r x)
  exact ⟨hValid, fun hx => hYes ((hDom x).mpr hx), fun hx => hNo (fun hh => hx ((hDom x).mp hh))⟩

open ExecutableFieldTables

/-- Both halves of RE-completeness of the exact numeric promise problem.
The sole remaining upstream mathematical input is ambient reconstruction. -/
theorem promise_complete_of_reconstruction
    (hRec : AmbientReconstruction pinnedRank (EJPrecisionBounds.bounds pinnedRank) machine) :
    REPred accepts ∧ ∀ {α : Type} [Primcodable α] {p : α → Prop}, REPred p → WireReduction p := by
  obtain ⟨e, P, ht⟩ := exists_pinned_universal_output_of_reconstruction hRec
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, _, k, hk, H⟩ := ht
  exact ⟨accepts_re, fun hp => WireReduction.comp_halt hp
    (halt_reduction labelEquiv T pinnedRank k hk C hC H)⟩

end Papers.LowTotalDegree.BCSHalting.VidickWirePromiseCompleteness
