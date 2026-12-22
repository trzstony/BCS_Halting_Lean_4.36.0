module

public import Papers.LowTotalDegree.BCSHalting.NumericMachineWireRows
public import Papers.LowTotalDegree.BCSHalting.NumericMachineWireComputability
public import Papers.LowTotalDegree.BCSHalting.AdjustableVerifierWireLaw
public import Papers.LowTotalDegree.BCSHalting.PositiveVerifierWire
import Mathlib.Tactic

/-! Numeric adjustable rows use the same integer schedule at the effective
coefficient and rescale only the coded mass, using the original branch tag. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericAdjustableWire

open Primrec Encodable Turing
open RationalComparisonRows VerifierWireFormat NumericWireCode PrimitiveGaussianCodes
open PrimitiveGaussianRecursion
open NumericMachineWireRows NumericVerifierIndices NumericRepetitionCount
open NumericComparisonParity (D Y)
open PrecisionMachineChecks (checks)
open MatrixMachineVerifier
open AdjustableVerifierRepetition ComparisonAdjustableGap

def factor (α : ℚ) (j : ℕ) : RatCode :=
  bif j.bodd then ofRat (200 * α) else ofRat ((1 - α) / (199 / 200))

private theorem factor_left (α : ℚ) (j : ℕ) :
    ratValue (factor α (BaseLayoutNumericCodes.left j)) = (1 - α) / (199 / 200) := by
  change ratValue (bif (Nat.bit false j).bodd then ofRat (200 * α)
    else ofRat ((1 - α) / (199 / 200))) = _
  simp [ratValue_ofRat]

private theorem factor_right (α : ℚ) (j : ℕ) :
    ratValue (factor α (BaseLayoutNumericCodes.right j)) = 200 * α := by
  change ratValue (bif (Nat.bit true j).bodd then ofRat (200 * α)
    else ofRat ((1 - α) / (199 / 200))) = _
  simp [ratValue_ofRat]

theorem factor_rec (α : ℚ) : Primrec (factor α) :=
  Primrec.cond nat_bodd (const _) (const _)

def scaleRow (s : RatCode) (r : RowCode) : RowCode :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2.1, mulCode s r.2.2.2.2)

theorem scaleRow_rec : Primrec₂ scaleRow := by
  have h₁ : Primrec (fun p : RatCode × RowCode => p.2.1) := fst.comp snd
  have h₂ : Primrec (fun p : RatCode × RowCode => p.2.2.1) := fst.comp (snd.comp snd)
  have h₃ : Primrec (fun p : RatCode × RowCode => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have h₄ : Primrec (fun p : RatCode × RowCode => p.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have h₅ : Primrec (fun p : RatCode × RowCode => p.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  exact (h₁.pair (h₂.pair (h₃.pair (h₄.pair (mulCode_rec.comp fst h₅))))).to₂

theorem realize_scaleRow (s : RatCode) (r : RowCode) :
    realize (scaleRow s r) = { realize r with mass := ratValue s * (realize r).mass } := by
  unfold scaleRow realize
  rw [ratValue_mul]

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

def adjustedRows (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (α : ℚ) (u : List Γ) : List RowCode :=
  (tapeIndexCodes e n k hk M C u).map fun j => scaleRow (factor α j)
    (numericRow e T n k hk M C (u, j))

omit [CharP F 2] in
theorem adjustedRows_computable (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (α : ℚ) : Computable (adjustedRows e T n k hk M C α) := by
  apply ComputableListMap.list_map _ _ 0 (tapeIndexCodes_computable e n k hk M C)
  exact (scaleRow_rec.to_comp.comp ((factor_rec α).to_comp.comp Computable.snd)
    (NumericMachineWireComputability.numericRow_computable e T n k hk M C)).to₂

def positiveRows (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (α : ℚ) (u : List Γ) : List RowCode :=
  (adjustedRows e T n k hk M C α u).filter positive

omit [CharP F 2] in
theorem positiveRows_computable (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (α : ℚ) : Computable (positiveRows e T n k hk M C α) := by
  have h : Primrec (fun L : List RowCode => L.filter positive) :=
    PrecisionGateComputability.filter_rec _ _ .id (positive_rec.comp snd).to₂
  exact h.to_comp.comp (adjustedRows_computable e T n k hk M C α)

section Typed

open BaseLayoutNumericCodes (left right)
open AdjustableVerifierSerialization (codeAt)
open RationalVerifierCode (mix Code)

variable {X V : Type} [Fintype X] [Fintype V] [Encodable X] [Encodable V] {b r : ℕ}

set_option synthInstance.maxSize 850 in
set_option maxHeartbeats 500000 in
-- Compare the two dependent row encoders at the same typed branch index.
theorem typedRow_eq (e : F ≃ Fin q) (T : TraceTable F) (P : AffineGameReuse.Data X V r)
    (hb : ∀ x, P.width x ≤ b) (hr : 0 < r) (α : ℚ) (hα : 0 < α) (hα₁ : α < 1)
    (i : SerializedRevisedVerifier.Index (F := F) (b := b) P) :
    let _ : Encodable F := Encodable.ofEquiv (Fin q) e
    { NumericTypedWire.wireRow e T P hb hr i with
      mass := ratValue (factor α (NumericTypedWire.index e P i)) *
        (NumericTypedWire.wireRow e T P hb hr i).mass } =
      encodeRow (codeAt e T P hb hr α hα hα₁) i := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  have hRow : (SerializedRevisedVerifier.code e T P hb hr).row i =
      (codeAt e T P hb hr α hα hα₁).row i := rfl
  have hMass :
      ratValue (factor α (NumericTypedWire.index e P i)) *
        (SerializedRevisedVerifier.code e T P hb hr).mass i =
      (codeAt e T P hb hr α hα hα₁).mass i := by
    rcases i with j | j | j
    · rw [NumericTypedWire.index_comp]
      simp only [factor_left, SerializedRevisedVerifier.code, codeAt, mix, Sum.elim_inl]
      ring
    · rw [NumericTypedWire.index_left]
      simp only [factor_right, SerializedRevisedVerifier.code, codeAt, mix, Sum.elim_inr,
        Sum.elim_inl]
      ring
    · rw [NumericTypedWire.index_right]
      simp only [factor_right, SerializedRevisedVerifier.code, codeAt, mix, Sum.elim_inr]
      ring
  unfold NumericTypedWire.wireRow encodeRow
  simp only [hMass, hRow]

end Typed

set_option maxSynthPendingDepth 55 in
set_option synthInstance.maxSize 1500 in
set_option maxHeartbeats 700000 in
-- Elaborate the exact finite row order at the decoded repetition count.
theorem rows_exact_at (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (α : ℚ) (hα : 0 < α) (hα₁ : α < 1)
    (u : List Γ) (hC : 0 < ratValue C) :
    (adjustedRows e T n k hk M C α u).map realize =
      let c := checks n k hk (EJPrecisionBounds.bounds n) M u
      let _ := variableOrder (n + 1) c M u
      let P := MatrixMachineBase.layout (n + 1) c M u
      let r := copies n k hk M C u
      AdjustableVerifierSerialization.serialize e T (D n k hk M u r)
        (BaseToRevisedVerifier.repeatedWidth P)
        (MachineNumericCopies.copies_pos n k hk M C u hC) α hα hα₁ := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let P := MatrixMachineBase.layout (n + 1) c M u
  let r := copies n k hk M C u
  let b := r * Fintype.card (Y n k hk M u)
  have hr : 0 < r := MachineNumericCopies.copies_pos n k hk M C u hC
  have hb : ∀ x, (D n k hk M u r).width x ≤ b := BaseToRevisedVerifier.repeatedWidth P
  change (adjustedRows e T n k hk M C α u).map realize =
    AdjustableVerifierSerialization.serialize e T (D n k hk M u r) hb hr α hα hα₁
  unfold adjustedRows
  rw [List.map_map, tapeIndexCodes_exact e n k hk M C u]
  unfold NumericVerifierIndices.typedIndexCodes BaseCodeRecognition.finiteCodes
    AdjustableVerifierSerialization.serialize VerifierWireFormat.serialize
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  rw [Function.comp_apply, Function.comp_apply, realize_scaleRow]
  have hi : NumericTypedWire.index e (D n k hk M u r) j = Encodable.encode j := rfl
  rw [← hi, numericRow_exact_at e T n k hk M C u r rfl hr hb]
  exact typedRow_eq e T (D n k hk M u r) hb hr α hα hα₁ j

end Papers.LowTotalDegree.BCSHalting.NumericAdjustableWire
