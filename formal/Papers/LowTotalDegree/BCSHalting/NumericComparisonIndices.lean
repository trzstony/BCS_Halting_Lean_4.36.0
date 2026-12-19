module

public import Papers.LowTotalDegree.BCSHalting.FiniteWireTupleCodes
public import Papers.LowTotalDegree.BCSHalting.NumericBaseAlphabet
public import Papers.LowTotalDegree.BCSHalting.NumericRepetitionCount
public import Papers.LowTotalDegree.BCSHalting.RationalComparisonRows

/-! Exact numeric enumeration of the comparison branch's row indices,
including tape-dependent tuples, trace multipliers, and the padded masks. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericComparisonIndices

open Primrec Turing FiniteWireCodes FiniteWireTupleCodes BaseCodeRecognition
open NumericBaseAlphabet NumericRepetitionCount PrimitiveGaussianCodes
open ThreeVariableVerifierCore RationalComparisonRows

def comparisonCodes (X Y field trace : List ℕ) (b r : ℕ) : List ℕ :=
  pairCodes (pairCodes trace field)
    (pairCodes (pairCodes X Y) (pairCodes (tupleCodes field b) (tupleCodes field r)))

theorem comparisonCodes_cover {X Y F : Type} [Encodable X] [Encodable Y] [Encodable F]
    [Field F] [DecidableEq F] {xs ys field trace : List ℕ} {b r : ℕ}
    (hx : Covers xs X) (hy : Covers ys Y) (hf : Covers field F)
    (ht : Covers trace (TraceIndex F)) :
    Covers (comparisonCodes xs ys field trace b r) (RowIndex X Y F b r) :=
  pairCodes_cover (pairCodes_cover ht hf)
    (pairCodes_cover (pairCodes_cover hx hy)
      (pairCodes_cover (tupleCodes_cover hf b) (tupleCodes_cover hf r)))

theorem comparisonCodes_computable {A : Type} [Primcodable A] {X Y field trace : A → List ℕ}
    {b r : A → ℕ} (hx : Computable X) (hy : Computable Y)
    (hf : Computable field) (ht : Computable trace) (hb : Computable b) (hr : Computable r) :
    Computable fun p => comparisonCodes (X p) (Y p) (field p) (trace p) (b p) (r p) := by
  have hOuter := pairCodes_rec.to_comp.comp ht hf
  have hQuestion := pairCodes_rec.to_comp.comp hx hy
  have hMask := pairCodes_rec.to_comp.comp (tupleCodes_rec.to_comp.comp hf hb)
    (tupleCodes_rec.to_comp.comp hf hr)
  exact pairCodes_rec.to_comp.comp hOuter (pairCodes_rec.to_comp.comp hQuestion hMask)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def tapeComparisonCodes (F : Type) [Fintype F] [Encodable F] [Field F] [DecidableEq F]
    (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) : List ℕ :=
  let r := copies n k hk M C u
  canonicalCodes (comparisonCodes
    (tupleCodes (tapeRows n k hk M u) r) (tupleCodes (tapeVars n k hk M u) r)
    (finiteCodes (A := F)) (finiteCodes (A := TraceIndex F))
    (r * numericVarCount n k hk M u) r)

theorem tapeComparisonCodes_computable (F : Type) [Fintype F] [Encodable F] [Field F]
    [DecidableEq F] (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode) :
    Computable (tapeComparisonCodes F n k hk M C) := by
  have hr := copies_computable n k hk M C
  have hX := tupleCodes_rec.to_comp.comp (tapeRows_computable n k hk M) hr
  have hY := tupleCodes_rec.to_comp.comp (tapeVars_computable n k hk M) hr
  have hB := nat_mul.to_comp.comp hr (numericVarCount_computable n k hk M)
  exact canonicalCodes_rec.to_comp.comp
    (comparisonCodes_computable hX hY (Computable.const _) (Computable.const _) hB hr)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 650 in
theorem tapeComparisonCodes_exact (F : Type) [Fintype F] [Encodable F] [Field F]
    [DecidableEq F] (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) :
    let c := PrecisionMachineChecks.checks n k hk (EJPrecisionBounds.bounds n) M u
    let p := MatrixMachineBase.signedRelators (n + 1) c M u
    let X := MatrixMachineBase.Row (n + 1) p
    let Y := MatrixMachineBase.Variable (n + 1) p
    let r := copies n k hk M C u
    tapeComparisonCodes F n k hk M C u =
      finiteCodes (A := RowIndex (Fin r → X) (Fin r → Y) F (r * Fintype.card Y) r) := by
  let p := MatrixMachineBase.signedRelators (n + 1)
    (PrecisionMachineChecks.checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let X := MatrixMachineBase.Row (n + 1) p
  let Y := MatrixMachineBase.Variable (n + 1) p
  let r := copies n k hk M C u
  have hX : Covers (tapeRows n k hk M u) X := by
    rw [(tapeCodes_exact n k hk M u).1]
    exact covers_finiteCodes X
  have hY : Covers (tapeVars n k hk M u) Y := by
    rw [(tapeCodes_exact n k hk M u).2]
    exact covers_finiteCodes Y
  have hB : numericVarCount n k hk M u = Fintype.card Y := numericVarCount_exact n k hk M u
  change tapeComparisonCodes F n k hk M C u =
    finiteCodes (A := RowIndex (Fin r → X) (Fin r → Y) F (r * Fintype.card Y) r)
  unfold tapeComparisonCodes
  rw [hB]
  exact canonicalCodes_exact (comparisonCodes_cover
    (X := Fin r → X) (Y := Fin r → Y) (F := F) (b := r * Fintype.card Y) (r := r)
    (tupleCodes_cover (A := X) hX r) (tupleCodes_cover (A := Y) hY r)
    (covers_finiteCodes F) (covers_finiteCodes (TraceIndex F)))

end Papers.LowTotalDegree.BCSHalting.NumericComparisonIndices
