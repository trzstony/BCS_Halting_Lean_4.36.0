module

public import Papers.LowTotalDegree.BCSHalting.PrecisionComputableVerifierEndpoint
public import Papers.LowTotalDegree.BCSHalting.UniversalFiniteTM0

/-! Specialize the exact computable verifier to the one fixed finite
universal machine for HALT. The varying program contributes only its tape. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.UniversalComputableVerifierEndpoint

open Turing RationalComparisonRows NumericWireCode
open PrecisionVerifierEndpoint PrecisionComputableVerifierEndpoint
open PrecisionFixedVerifier PrecisionUniformFromRankModel
open UniversalTM0Pipeline (Program)
open UniversalTM0TapeComputability (programTape programTape_computable)
open UniversalFiniteTM0 (machine machine_dom)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

def UniversalOutputSpec (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) : Prop :=
  MachineOutputSpec e T n k hk machine C hC ∧
    ∃ emit : Program → List RowCode, Computable emit ∧ ∀ p : Program,
      (emit p).map realize = endpointRows e T n k hk machine C hC (programTape p) ∧
      ((TM0.eval machine (programTape p)).Dom ↔ (p.eval 0).Dom)

theorem attachUniversal (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) (H : MachineOutputSpec e T n k hk machine C hC) :
    UniversalOutputSpec e T n k hk C hC := by
  obtain ⟨emit, hc, hf⟩ := emitter_reindex e T n k hk machine C hC
    programTape programTape_computable
  exact ⟨H, emit, hc, fun p => ⟨hf p, machine_dom p⟩⟩

theorem exists_universal_output_of_cutoff (e : F ≃ Fin q) (T : TraceTable F)
    (hq : 6400 ≤ Fintype.card F) (n : ℕ)
    (hCut : UniformCutoff n (EJPrecisionBounds.bounds n) machine) :
    ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
      UniversalOutputSpec e T n k hk C hC := by
  obtain ⟨C, hC, hHalf, k, hk, H⟩ := exists_exact_verifier_of_cutoff e T hq n machine hCut
  exact ⟨C, hC, hHalf, k, hk, attachUniversal e T n k hk C hC H⟩

open ExecutableFieldTables

/-- Uniform reconstruction on the one finite universal machine yields a
total numeric emitter for the same audited verifier on each HALT input. -/
theorem exists_pinned_universal_output_of_reconstruction
    (hRec : AmbientReconstruction pinnedRank (EJPrecisionBounds.bounds pinnedRank) machine) :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, ∃ P : Certified 8192 (GaloisField 2 13) e,
      let _ := labelField P.tables e P.valid
      let _ := charTwo P.tables e P.valid
      let _ := algebra P.tables e P.valid
      let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
      ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
        UniversalOutputSpec labelEquiv T pinnedRank k hk C hC := by
  obtain ⟨e, P, hs⟩ := exists_pinned_output_of_reconstruction machine hRec
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, hHalf, k, hk, H⟩ := hs
  exact ⟨e, P, C, hC, hHalf, k, hk, attachUniversal labelEquiv T pinnedRank k hk C hC H⟩

end Papers.LowTotalDegree.BCSHalting.UniversalComputableVerifierEndpoint
