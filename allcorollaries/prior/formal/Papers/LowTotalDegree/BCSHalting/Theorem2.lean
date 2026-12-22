module

public import Papers.LowTotalDegree.BCSHalting.ALTFiniteReconstruction
public import Papers.LowTotalDegree.BCSHalting.UniversalTaggedWireInput
import Mathlib.Tactic

/-! The native exact three-variable theorem, with the proved coordinate
reconstruction discharged on the one finite universal machine. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.Theorem2

open Turing PrecisionCoordinateReconstruction PrecisionUniformFromRankModel
open PrecisionVerifierEndpoint UniversalComputableVerifierEndpoint
open ExecutableFieldTables RationalComparisonRows
open UniversalTM0Pipeline (Program)
open UniversalTM0TapeComputability (programTape)
open UniversalFiniteTM0 (machine)
open PrecisionComputableVerifierEndpoint NumericWireCode

theorem ambient_reconstruction :
    AmbientReconstruction pinnedRank (EJPrecisionBounds.bounds pinnedRank) machine :=
  ambient_of_coordinate_reconstruction ALTFiniteReconstruction.coordinate_reconstruction

/-- A total computable emitter for the exact original verifier, with
attained perfect completeness, soundness at most 0.914, and same-state
projective recovery for literal parallel repetition. -/
theorem exists_pinned_universal_output :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, ∃ P : Certified 8192 (GaloisField 2 13) e,
      let _ := labelField P.tables e P.valid
      let _ := charTwo P.tables e P.valid
      let _ := algebra P.tables e P.valid
      let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
      ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
        UniversalOutputSpec labelEquiv T pinnedRank k hk C hC :=
  exists_pinned_universal_output_of_reconstruction ambient_reconstruction

/-- Specialize a partial-recursive program to its specified input. -/
def programWithInput (p : Program × ℕ) : Program :=
  Nat.Partrec.Code.comp p.1 (Nat.Partrec.Code.const p.2)

theorem programWithInput_computable : Computable programWithInput :=
  (Nat.Partrec.Code.primrec₂_comp.comp Primrec.fst
    (Nat.Partrec.Code.primrec_const.comp Primrec.snd)).to_comp

theorem programWithInput_eval (p : Program × ℕ) :
    (programWithInput p).eval 0 = p.1.eval p.2 := by
  change (Nat.Partrec.Code.eval (Nat.Partrec.Code.const p.2) 0).bind p.1.eval = p.1.eval p.2
  rw [Nat.Partrec.Code.eval_const]
  exact Part.bind_some p.2 (fun x => p.1.eval x)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

/-- The pair-input version keeps the same global cutoff and the same
literal wire, rather than recompiling the universal machine. -/
def PairedOutputSpec (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) : Prop :=
  MachineOutputSpec e T n k hk machine C hC ∧
    ∃ emit : Program × ℕ → List RowCode, Computable emit ∧ ∀ p,
      (emit p).map realize = endpointRows e T n k hk machine C hC
        (programTape (programWithInput p)) ∧
      ((TM0.eval machine (programTape (programWithInput p))).Dom ↔ (p.1.eval p.2).Dom)

theorem attach_input (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) (H : UniversalOutputSpec e T n k hk C hC) :
    PairedOutputSpec e T n k hk C hC := by
  obtain ⟨H, emit, hE, hSpec⟩ := H
  refine ⟨H, emit ∘ programWithInput, hE.comp programWithInput_computable, fun p => ?_⟩
  exact ⟨(hSpec (programWithInput p)).1,
    (hSpec (programWithInput p)).2.trans (by rw [programWithInput_eval])⟩

theorem exists_pinned_paired_output :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, ∃ P : Certified 8192 (GaloisField 2 13) e,
      let _ := labelField P.tables e P.valid
      let _ := charTwo P.tables e P.valid
      let _ := algebra P.tables e P.valid
      let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
      ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
        PairedOutputSpec labelEquiv T pinnedRank k hk C hC := by
  obtain ⟨e, P, h⟩ := exists_pinned_universal_output
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, hHalf, k, hk, H⟩ := h
  exact ⟨e, P, C, hC, hHalf, k, hk, attach_input labelEquiv T pinnedRank k hk C hC H⟩

end Papers.LowTotalDegree.BCSHalting.Theorem2
