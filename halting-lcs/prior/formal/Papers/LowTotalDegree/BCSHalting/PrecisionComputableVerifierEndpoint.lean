module

public import Papers.LowTotalDegree.BCSHalting.PrecisionVerifierEndpoint
public import Papers.LowTotalDegree.BCSHalting.NumericMachineWireRows
public import Papers.LowTotalDegree.BCSHalting.NumericMachineWireComputability

/-! Attach exact total numeric emission to the already audited verifier
endpoint, without duplicating its strategy or value statements. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionComputableVerifierEndpoint

open Turing RationalComparisonRows VerifierWireFormat PrimitiveGaussianCodes
open MatrixMachineBase MatrixMachineVerifier MatrixMachineGap MatrixMachineConditionalVerifier
open PrecisionMachineChecks PrecisionFixedVerifier PrecisionUniformFromRankModel
open PrecisionVerifierEndpoint NumericWireCode

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Primcodable Γ] [Primcodable Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1050 in
def endpointRows (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : ℚ) (hC : 0 < C) (u : List Γ) : List WireRow :=
  PositiveVerifierWire.support (machineRows e T (n + 1)
    (checks n k hk (EJPrecisionBounds.bounds n) M u) M u C
    (machineOutput n k hk (EJPrecisionBounds.bounds n) M u).2 hC
    (tolerance_pos n k hk (EJPrecisionBounds.bounds n) M u))

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 1100 in
theorem endpointRows_eq (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : ℚ) (hC : 0 < C) (u : List Γ) :
    endpointRows e T n k hk M C hC u =
      let h := EJPrecisionBounds.bounds n
      let c := checks n k hk h M u
      let D := layout (n + 1) c M u
      let g := machineGap (n + 1) c M u (machineOutput n k hk h M u).2
      let hg := machineGap_pos (n + 1) c M u (tolerance_pos n k hk h M u)
      let _ := variableOrder (n + 1) c M u
      PrecisionVerifierEndpoint.rows e T D C g hC hg := rfl

private theorem endpointRows_congr (e : F ≃ Fin q) (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (C₁ C₂ : ℚ) (h₁ : 0 < C₁) (h₂ : 0 < C₂) (h : C₁ = C₂) :
    endpointRows e T n k hk M C₁ h₁ u = endpointRows e T n k hk M C₂ h₂ u := by
  subst C₂
  rfl

def ComputableMachineOutputSpec (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : ℚ) (hC : 0 < C) : Prop :=
  MachineOutputSpec e T n k hk M C hC ∧
    ∃ emit : List Γ → List RowCode, Computable emit ∧
      ∀ u : List Γ, (emit u).map realize = endpointRows e T n k hk M C hC u

theorem exactEmitter (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : ℚ) (hC : 0 < C) :
    ∃ emit : List Γ → List RowCode, Computable emit ∧
      ∀ u : List Γ, (emit u).map realize = endpointRows e T n k hk M C hC u := by
  let c := ofRat C
  have hc := ratValue_ofRat C
  have hcPos : 0 < ratValue c := hc.symm ▸ hC
  refine ⟨NumericMachineWireRows.positiveRows e T n k hk M c,
    NumericMachineWireComputability.positiveRows_computable e T n k hk M c, ?_⟩
  intro u
  have hEq := NumericMachineWireRows.positiveRows_exact e T n k hk M c u hcPos
  change (NumericMachineWireRows.positiveRows e T n k hk M c u).map realize =
    endpointRows e T n k hk M C hC u
  have h := MachineNumericCopies.rows_eq e T n k hk M u c hcPos
  rw [hEq]
  have hSupport := congrArg PositiveVerifierWire.support h
  have hTransport := endpointRows_congr e T n k hk M u (ratValue c) C hcPos hC hc
  exact hSupport.trans hTransport

theorem attach (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : ℚ) (hC : 0 < C)
    (H : MachineOutputSpec e T n k hk M C hC) :
    ComputableMachineOutputSpec e T n k hk M C hC :=
  ⟨H, exactEmitter e T n k hk M C hC⟩

theorem exists_computable_output_of_cutoff (e : F ≃ Fin q) (T : TraceTable F)
    (hq : 6400 ≤ Fintype.card F) (n : ℕ) (M : TM0.Machine Γ Λ)
    (hCut : UniformCutoff n (EJPrecisionBounds.bounds n) M) :
    ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
      ComputableMachineOutputSpec e T n k hk M C hC := by
  obtain ⟨C, hC, hHalf, k, hk, H⟩ := exists_exact_verifier_of_cutoff e T hq n M hCut
  exact ⟨C, hC, hHalf, k, hk, attach e T n k hk M C hC H⟩

theorem emitter_reindex {A : Type} [Primcodable A] (e : F ≃ Fin q) (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : ℚ) (hC : 0 < C)
    (tape : A → List Γ) (ht : Computable tape) :
    ∃ emit : A → List RowCode, Computable emit ∧
      ∀ a : A, (emit a).map realize = endpointRows e T n k hk M C hC (tape a) := by
  obtain ⟨emit, hc, h⟩ := exactEmitter e T n k hk M C hC
  exact ⟨fun a => emit (tape a), hc.comp ht, fun a => h (tape a)⟩

open ExecutableFieldTables

theorem exists_pinned_computable_output_of_reconstruction (M : TM0.Machine Γ Λ)
    (hRec : AmbientReconstruction pinnedRank (EJPrecisionBounds.bounds pinnedRank) M) :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, ∃ P : Certified 8192 (GaloisField 2 13) e,
      let _ := labelField P.tables e P.valid
      let _ := charTwo P.tables e P.valid
      let _ := algebra P.tables e P.valid
      let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
      ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
        ComputableMachineOutputSpec labelEquiv T pinnedRank k hk M C hC := by
  obtain ⟨e, P, h⟩ := exists_pinned_output_of_reconstruction (Γ := Γ) (Λ := Λ) M hRec
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, hHalf, k, hk, H⟩ := h
  exact ⟨e, P, C, hC, hHalf, k, hk, attach labelEquiv T pinnedRank k hk M C hC H⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionComputableVerifierEndpoint
