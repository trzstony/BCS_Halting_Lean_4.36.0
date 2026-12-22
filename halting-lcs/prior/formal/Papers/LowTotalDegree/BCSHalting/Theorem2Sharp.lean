module

public import Papers.LowTotalDegree.BCSHalting.Theorem2
public import Papers.LowTotalDegree.BCSHalting.RecoverySharpConstant

/-! The literal numeric wire of Theorem 2 with the sharp recovery constant. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.Theorem2Sharp

open Turing PrecisionVerifierEndpoint PrecisionComputableVerifierEndpoint
open ExecutableFieldTables RationalComparisonRows NumericWireCode
open QuantumParallelRepetition ThreeVariableVerifierCore VerifierWireFormat FixedWireLink
open BaseToRevisedVerifier MatrixMachineBase MatrixMachineVerifier MatrixMachineGap
open PrecisionMachineChecks PrecisionFixedVerifier PrecisionUniformFromRankModel
open UniversalTM0Pipeline (Program)
open UniversalTM0TapeComputability (programTape)
open UniversalFiniteTM0 (machine)

section Exact

variable {F X V : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V] {q : ℕ}

set_option synthInstance.maxSize 980 in
/-- The original fixed-weight verifier with the exact stated 52000 Bη bound. -/
def SharpVerifier (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (yes : Prop) : Prop :=
  let L := rows e T D C g hC hg
  let G := representedGame e T D C g hC hg
  let RB := (BaseGame.game D).repeat (copyCount V C g)
  ((∀ r ∈ L, Function.Injective r.atSlot ∧ 0 < r.mass) ∧ (L.map WireRow.mass).sum = 1) ∧
  (let _ : Encodable F := Encodable.ofEquiv (Fin q) e
   ∀ r v, (wireWeight L (encodeEquation r) (Encodable.encode v) : ℝ) = G.questionWeight r v) ∧
  (yes → ∃ S : Strategy G, S.winProbability = 1) ∧
  (¬ yes → entangledValue G ≤ 914 / 1000) ∧
  (∀ W : Strategy G, ∃ S : Strategy RB,
    S.Alice = W.Alice ∧ S.Bob = W.Bob ∧ HEq S.state W.state ∧ GameDilation.IsProjective S ∧
      1 - S.winProbability ≤ 52000 * RecoverySharpConstant.constant * (1 - W.winProbability))

set_option synthInstance.maxSize 980 in
theorem sharp_of_exact (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (yes : Prop) (hq : 6400 ≤ Fintype.card F)
    (h : ExactVerifier e T D C g hC hg yes) : SharpVerifier e T D C g hC hg yes := by
  obtain ⟨hW, hL, hY, hN, _⟩ := h
  exact ⟨hW, hL, hY, hN, RecoverySharpConstant.recover_serialized_repetition D e T C g hC hg hq⟩

end Exact

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1700 in
def SharpMachineOutputSpec (e : F ≃ Fin q) (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (C : ℚ) (hC : 0 < C) : Prop :=
  ∀ u,
    let h := EJPrecisionBounds.bounds n
    let c := checks n k hk h machine u
    let D := layout (n + 1) c machine u
    let g := machineGap (n + 1) c machine u (machineOutput n k hk h machine u).2
    let hg := machineGap_pos (n + 1) c machine u (tolerance_pos n k hk h machine u)
    let _ := variableOrder (n + 1) c machine u
    SharpVerifier e T D C g hC hg ((TM0.eval machine u).Dom)

def SharpPairedOutputSpec (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) : Prop :=
  SharpMachineOutputSpec e T n k hk C hC ∧
    ∃ emit : Program × ℕ → List RowCode, Computable emit ∧ ∀ p,
      (emit p).map realize = endpointRows e T n k hk machine C hC
        (programTape (Theorem2.programWithInput p)) ∧
      ((TM0.eval machine (programTape (Theorem2.programWithInput p))).Dom ↔ (p.1.eval p.2).Dom)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1700 in
theorem sharp_paired_of_exact (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) (hq : 6400 ≤ Fintype.card F)
    (h : Theorem2.PairedOutputSpec e T n k hk C hC) : SharpPairedOutputSpec e T n k hk C hC := by
  refine ⟨?_, h.2⟩
  intro u
  let := variableOrder (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) machine u) machine u
  exact sharp_of_exact e T _ C _ hC _ _ hq (h.1 u)

/-- The native fixed-weight halting wire with the numerical 0.914 no-case and exact recovery. -/
theorem exists_pinned_sharp_paired_output :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, ∃ P : Certified 8192 (GaloisField 2 13) e,
      let _ := labelField P.tables e P.valid
      let _ := charTwo P.tables e P.valid
      let _ := algebra P.tables e P.valid
      let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
      ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
        SharpPairedOutputSpec labelEquiv T pinnedRank k hk C hC := by
  obtain ⟨e, P, h⟩ := Theorem2.exists_pinned_paired_output
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, hHalf, k, hk, H⟩ := h
  have hq : 6400 ≤ Fintype.card (Label 8192) := by
    rw [Fintype.card_congr (labelEquiv : Label 8192 ≃ Fin 8192), Fintype.card_fin]
    decide
  exact ⟨e, P, C, hC, hHalf, k, hk, sharp_paired_of_exact labelEquiv T pinnedRank k hk C hC hq H⟩

end Papers.LowTotalDegree.BCSHalting.Theorem2Sharp
