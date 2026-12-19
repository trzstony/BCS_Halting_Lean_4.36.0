module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearHonestWire
public import Papers.LowTotalDegree.BCSHalting.ALTFiniteReconstruction
import Mathlib.Tactic

/-! Apply the verified self-code diagonal to the literal fixed 0.914
compiler. The halting contradiction uses its own honest row projectors
and the exact finite solution group of those positive numeric rows. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearCompilerEndpoint

open Turing QuantumParallelRepetition ConcreteVerifierPerfect VerifierPerfectIncidence
open NonhyperlinearWireGroup NonhyperlinearIncidenceModel NonhyperlinearHonestWire
open BaseToRevisedVerifier PrecisionComputableVerifierEndpoint PrecisionVerifierEndpoint
open MatrixMachineVerifier (variableOrder)
open MatrixMachineBase MatrixMachineGap MatrixMachineConditionalVerifier PrecisionMachineChecks
open UniversalTM0Pipeline (Program)
open UniversalTM0TapeComputability (programTape)
open UniversalFiniteTM0 (machine)
open UniversalComputableVerifierEndpoint
open NumericWireCode RationalComparisonRows
open ExecutableVerifierRows

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

section Base

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V]

set_option synthInstance.maxSize 900 in
-- The repeated affine measurements have the actual tensor-powered dimension.
theorem mark_survives_base (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (L : List RowCode)
    (hL : L.map realize = rows e T D C g hC hg) {m : ℕ} (hm : 0 < m)
    (S : BaseGame.OperatorSolution D m) : marked L ≠ 1 := by
  let P := AffineProjectorTensor.repeatProjectors (BaseAffineData.affineProjectors S)
    (copyCount V C g)
  obtain ⟨Q, hQ⟩ := serialize_hasRows e T P (repeatedWidth D) (copyCount_pos C g hC hg)
  apply mark_survives_of_incidence Q L (pow_pos hm _)
  intro r hr
  have hR : realize r ∈ rows e T D C g hC hg := hL ▸ List.mem_map_of_mem hr
  exact hQ (realize r) hR

end Base

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1700 in
-- Keep the exact precision instance and literal repeated verifier rows.
theorem halts_mark_survives (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) (p : Program) (L : List RowCode)
    (hL : L.map realize = endpointRows e T n k hk machine C hC (programTape p))
    (hp : (p.eval 0).Dom) : marked L ≠ 1 := by
  let u := programTape p
  let h := EJPrecisionBounds.bounds n
  let c := checks n k hk h machine u
  let D := layout (n + 1) c machine u
  let g := machineGap (n + 1) c machine u (machineOutput n k hk h machine u).2
  let hg := machineGap_pos (n + 1) c machine u (tolerance_pos n k hk h machine u)
  let := variableOrder (n + 1) c machine u
  obtain ⟨m, hm, ⟨S⟩⟩ := halts_has_operatorSolution (n + 1) c machine u
    (checks_true n k hk h machine u) ((UniversalFiniteTM0.machine_dom p).mpr hp)
  have he : L.map realize = rows e T D C g hC hg :=
    hL.trans (endpointRows_eq e T n k hk machine C hC u)
  exact mark_survives_base e T D C g hC hg L he hm S

theorem exists_self_code_for_universal_rows (e : F ≃ Fin q) (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (C : ℚ) (hC : 0 < C)
    (H : UniversalOutputSpec e T n k hk C hC) :
    ∃ (emit : Program → List RowCode), Computable emit ∧
      (∀ p, (emit p).map realize = endpointRows e T n k hk machine C hC (programTape p)) ∧
      ∃ p, ¬ (p.eval 0).Dom ∧ marked (emit p) ≠ 1 := by
  obtain ⟨_, emit, hEmit, hExact⟩ := H
  exact ⟨emit, hEmit, fun p => (hExact p).1,
    exists_compiler_no_marked emit hEmit fun p =>
      halts_mark_survives e T n k hk C hC p (emit p) (hExact p).1⟩

open ExecutableFieldTables

/-- A nonhalting program whose actual compiled verifier has nontrivial J,
for the single fixed field and rank selected by the checked theorem. -/
theorem pinned_self_code :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, ∃ P : Certified 8192 (GaloisField 2 13) e,
      let _ := labelField P.tables e P.valid
      let _ := charTwo P.tables e P.valid
      let _ := algebra P.tables e P.valid
      let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
      ∃ (C : ℚ) (hC : 0 < C) (k : ℕ) (hk : 0 < k) (emit : Program → List RowCode),
        Computable emit ∧ UniversalOutputSpec labelEquiv T pinnedRank k hk C hC ∧
        (∀ p, (emit p).map realize =
          endpointRows labelEquiv T pinnedRank k hk machine C hC (programTape p)) ∧
        ∃ p, ¬ (p.eval 0).Dom ∧ marked (emit p) ≠ 1 := by
  have hRec := PrecisionCoordinateReconstruction.ambient_of_coordinate_reconstruction
    (n := pinnedRank) (h := EJPrecisionBounds.bounds pinnedRank)
    (M₀ := machine) ALTFiniteReconstruction.coordinate_reconstruction
  obtain ⟨e, P, h⟩ := exists_pinned_universal_output_of_reconstruction hRec
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, _, k, hk, H⟩ := h
  obtain ⟨emit, he, hw, hx⟩ :=
    exists_self_code_for_universal_rows labelEquiv T pinnedRank k hk C hC H
  exact ⟨e, P, C, hC, k, hk, emit, he, H, hw, hx⟩

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearCompilerEndpoint
