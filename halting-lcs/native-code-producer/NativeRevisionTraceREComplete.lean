import NativeRevisionConsequencesTraceReverseLift
import NativeRevisionHammingREComplete
import NativeRevisionConsequencesActualTrace

/-! The arbitrary-input RE upper inclusion for signed-matrix trilinear
optimization. The finite ordinary solution-group marker recognizer is
the same as for permutation equations. A separating finite quotient
gives a central marker pair action and hence an exact signed trace-one
assignment, so it cannot accept any ε-small arbitrary-contraction input.
The lower inclusion uses the actual quadratic compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace HaltingLCS.NativeRevisionTraceREComplete

open Classical Matrix
open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting HaltingMarkerRepresentation
open NativeRevisionGroupSplit NativeRevisionGroupSplit.Search
open NativeRevisionGroupFinalWire (wire wire_rec wire_valid nameOrdinal square commutator
  rowProduct rowRelators relatorsOf ev_square extract_triples)
open NativeRevisionGroupActualGrowth (encode_decode_valid)
open NativeRevisionConsequencesTraceReverseLift
open NativeRevisionConsequencesTraceSignedPermutation NativeRevisionConsequencesTracePermutationFamily
open NativeRevisionConsequencesTraceNegative NativeRevisionConsequencesActualTrace
open NativeRevisionQuadraticFinal NativeHaltingLCSSpecification
open NativeActualRootPackets (RawInput encRaw)
open NativeFinalListGame (ValidEncodedRow decode)
open NativeRowSyntax (FinalWord NameWord encodeName)
open ExplicitCompiler (Name FinalRow)
open OrderedEmitValue (literalNameAt)
open NativeCorollaryCommunication
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

def Yes (L : List FinalWord) : Prop :=
  ∃ d, 0 < d ∧ ∃ S : Positive.LiteralSolution (Decoded L) d,
    ∀ v, SignedPermutation (S.reflection v)

def No (ε : ℝ) (L : List FinalWord) : Prop :=
  ∀ {N : Type} [Fintype N] [Nonempty N] (A : Name → Matrix N N ℂ),
    (∀ v, ‖A v‖ ≤ 1) →
    ‖(traceListAverage (Decoded L) A).trace / (Fintype.card N : ℂ)‖ ≤ ε

abbrev recognize := NativeRevisionHammingREComplete.recognize

theorem recognize_re : REPred recognize := NativeRevisionHammingREComplete.recognize_re

/-- Signed literal solutions satisfy the already checked exact
permutation-equation recognition premise. -/
theorem recognize_yes (L : List FinalWord) (h : Yes L) : recognize L := by
  obtain ⟨d,hd,S,hS⟩ := h
  let out := Decoded L
  let row (i : Fin out.length) (s : Fin 3) := literalNameAt (out[i.val]'i.isLt) s
  let b (i : Fin out.length) := (out[i.val]'i.isLt).rhs
  have hprod (i : Fin out.length) :
      S.reflection (row i 0) * S.reflection (row i 1) * S.reflection (row i 2) =
        if b i then -(1 : Matrix (Fin d) (Fin d) ℂ) else 1 := by
    rw [S.row_product i]
    change (ProjectiveLegalRows.signBit (out[i.val]'i.isLt).rhs : ℂ) •
      (1 : Matrix (Fin d) (Fin d) ℂ) = if (out[i.val]'i.isLt).rhs then -1 else 1
    cases (out[i.val]'i.isLt).rhs <;> simp [ProjectiveLegalRows.signBit]
  obtain ⟨P,J,hJ,hJfp,hP,hcen,hComm,hProd⟩ :=
    signed_family_lift S.reflection hS (fun v => by
      convert S.involution v using 1 <;> ext i j <;> simp [Matrix.one_apply])
      row b S.row_commute (fun i => by
        convert hprod i using 1 <;> ext x y <;> split <;> simp_all [Matrix.one_apply])
  apply NativeRevisionHammingREComplete.recognize_yes
  refine ⟨Fin d × Bool,inferInstance,⟨(⟨0,hd⟩,false)⟩,P,J,hJ,hJfp,hP,hcen,hComm,?_⟩
  intro i
  simpa [row,b,literalNameAt,mul_assoc] using hProd i

/-- The ordinary commutator relator enforces exactly centrality. -/
private theorem commute_of_relator {Q : Type} [Group Q] (u : ℕ → Q) (a b : ℕ)
    (h : ev u (commutator a b) = 1) : Commute (u a) (u b) := by
  have hh : u a * u b * (u a)⁻¹ * (u b)⁻¹ = 1 := by
    simpa [NativeRevisionGroupFinalWire.commutator,ev,letter,mul_assoc] using h
  have hc := congrArg (fun x : Q => x * u b * u a) hh
  change u a * u b = u b * u a
  simpa [mul_assoc] using hc

private def activeName (L : List FinalWord) (v : Name) : Prop :=
  ∃ r ∈ L, encodeName v = r.1 ∨ encodeName v = r.2.1 ∨ encodeName v = r.2.2.1

/-- Every accepted finite marker certificate for valid explicit rows
gives an exact contraction assignment, with no dependence on the
particular quadratic compiler. -/
theorem accepted_exact_trace (L : List FinalWord)
    (hv : ∀ r ∈ L, ValidEncodedRow r) (ha : recognize L) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (A : Name → Matrix R R ℂ),
      (∀ v, SignedPermutation (A v)) ∧ (∀ v, ‖A v‖ ≤ 1) ∧
      ∀ i : Fin (Decoded L).length,
        A ((Decoded L)[i.val]'i.isLt).a * A ((Decoded L)[i.val]'i.isLt).b *
          A ((Decoded L)[i.val]'i.isLt).c =
          if ((Decoded L)[i.val]'i.isLt).rhs then -(1 : Matrix R R ℂ) else 1 := by
  obtain ⟨Q,hQ,hF,f,_,hf⟩ := (accepts_iff_raw_quotient (wire_valid L)).mp ha
  let : Group Q := hQ
  let : Finite Q := hF
  let : Fintype Q := Fintype.ofFinite Q
  let u : ℕ → Q := fun a => f (PresentedGroup.of a)
  obtain ⟨hR,hM⟩ := quotient_assignment (wire L).2.1 (wire L).2.2 f hf
  have hJne : u 0 ≠ 1 := by simpa [wire,ev,letter,u] using hM
  have hJ : u 0 * u 0 = 1 := by
    have hh := hR _ (show square 0 ∈ relatorsOf L by simp [relatorsOf])
    simpa [ev_square] using hh
  have hcentral (r : FinalWord) (hr : r ∈ L) :
      Commute (u 0) (u (nameOrdinal r.1)) ∧
      Commute (u 0) (u (nameOrdinal r.2.1)) ∧
      Commute (u 0) (u (nameOrdinal r.2.2.1)) := by
    refine ⟨?_,?_,?_⟩ <;> apply commute_of_relator <;> apply hR <;>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,by simp [rowRelators]⟩)
  let J := leftRegular (u 0)
  have hJ' : J * J = 1 := by
    dsimp [J]
    rw [← map_mul,hJ,map_one]
  have hfree (x : Q) : J x ≠ x := by
    intro h
    apply hJne
    change u 0 * x = x at h
    exact mul_right_cancel (h.trans (one_mul x).symm)
  let P (v : Name) : Equiv.Perm Q :=
    if activeName L v then leftRegular (u (nameOrdinal (encodeName v))) else 1
  have hC (v : Name) : Commute (P v) J := by
    unfold P
    split
    · rename_i h
      obtain ⟨r,hr,hv'⟩ := h
      have hc := hcentral r hr
      have hc' : Commute (u 0) (u (nameOrdinal (encodeName v))) := by
        rcases hv' with he | he | he <;> rw [he]
        · exact hc.1
        · exact hc.2.1
        · exact hc.2.2
      exact hc'.symm.map leftRegular
    · exact Commute.one_left _
  let row (i : Fin (Decoded L).length) (s : Fin 3) :=
    literalNameAt ((Decoded L)[i.val]'i.isLt) s
  let rhs (i : Fin (Decoded L).length) := ((Decoded L)[i.val]'i.isLt).rhs
  have hProd (i : Fin (Decoded L).length) : P (row i 0) * P (row i 1) * P (row i 2) =
      if rhs i then J else 1 := by
    let r := L[i.val]'(by simpa [Decoded] using i.isLt)
    have hr : r ∈ L := List.getElem_mem _
    have hd : (Decoded L)[i.val]'i.isLt = decode r := by simp [Decoded,r]
    obtain ⟨haa,hbb,hcc⟩ := encode_decode_valid r (hv r hr)
    have hA : P (decode r).a = leftRegular (u (nameOrdinal r.1)) := by
      have h : activeName L (decode r).a := ⟨r,hr,Or.inl haa⟩
      simp [P,h,show encodeName (decode r).a = r.1 from haa]
    have hB : P (decode r).b = leftRegular (u (nameOrdinal r.2.1)) := by
      have h : activeName L (decode r).b := ⟨r,hr,Or.inr (Or.inl hbb)⟩
      simp [P,h,show encodeName (decode r).b = r.2.1 from hbb]
    have hC' : P (decode r).c = leftRegular (u (nameOrdinal r.2.2.1)) := by
      have h : activeName L (decode r).c := ⟨r,hr,Or.inr (Or.inr hcc)⟩
      simp [P,h,show encodeName (decode r).c = r.2.2.1 from hcc]
    change P (literalNameAt ((Decoded L)[i.val]'i.isLt) 0) *
      P (literalNameAt ((Decoded L)[i.val]'i.isLt) 1) *
      P (literalNameAt ((Decoded L)[i.val]'i.isLt) 2) =
        if ((Decoded L)[i.val]'i.isLt).rhs then J else 1
    rw [hd]
    change P (decode r).a * P (decode r).b * P (decode r).c =
      if (decode r).rhs then J else 1
    rw [hA,hB,hC']
    rw [← map_mul,← map_mul,extract_triples L u hR r hr]
    cases hb : r.2.2.2 <;> simp [J,decode,hb]
  obtain ⟨R,hR',hN,A,hA,hNorm,hp⟩ :=
    reverse_family P J hJ' hfree hC row rhs hProd
  let : Fintype R := hR'
  let : Nonempty R := hN
  exact ⟨R,hR',hN,A,hA,hNorm,fun i => by simpa [row,rhs,literalNameAt] using hp i⟩

theorem exact_trace_one {R : Type} [Fintype R] [Nonempty R] (L : List FinalRow)
    [Nonempty (Fin L.length)] (A : Name → Matrix R R ℂ)
    (hProd : ∀ i : Fin L.length,
      A (L[i.val]'i.isLt).a * A (L[i.val]'i.isLt).b * A (L[i.val]'i.isLt).c =
        if (L[i.val]'i.isLt).rhs then -(1 : Matrix R R ℂ) else 1) :
    (traceListAverage L A).trace / (Fintype.card R : ℂ) = 1 := by
  have hprod (i : Fin L.length) :
      NativeRevisionConsequencesTraceEmit.literalProduct A (L[i.val]'i.isLt) = (1 : Matrix R R ℂ) := by
    unfold NativeRevisionConsequencesTraceEmit.literalProduct
    rw [← mul_assoc,hProd i]
    cases (L[i.val]'i.isLt).rhs <;> simp
  simp only [traceListAverage,hprod,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  have hl : (L.length : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by simpa using (Fintype.card_pos : 0 < Fintype.card (Fin L.length))))
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hl,one_smul]
  simp [Matrix.trace_one,Fintype.card_ne_zero]

theorem recognize_no (ε : ℝ) (hε : ε < 1) (L : List FinalWord)
    (hv : ∀ r ∈ L, ValidEncodedRow r) (hne : 0 < L.length)
    (hNo : No ε L) : ¬ recognize L := by
  intro ha
  obtain ⟨R,hRt,hRne,A,_,hNorm,hProd⟩ := accepted_exact_trace L hv ha
  let : Fintype R := hRt
  let : Nonempty R := hRne
  let : Nonempty (Fin (Decoded L).length) := ⟨⟨0,by simpa [Decoded] using hne⟩⟩
  have h := hNo A hNorm
  rw [exact_trace_one (Decoded L) A hProd,norm_one] at h
  exact (not_le_of_gt hε) h

/-- RE-completeness on every valid nonempty explicit ternary row list,
with arbitrary contractions in the negative case. -/
theorem trace_re_complete (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    (∃ C : List FinalWord → Prop, REPred C ∧
      (∀ L, Yes L → C L) ∧
      (∀ L, (∀ r ∈ L, ValidEncodedRow r) → 0 < L.length → No ε L → ¬ C L)) ∧
    ∀ P : List Bool → Prop, REPred P →
      ∃ f : List Bool → List FinalWord,
        ComputableInPolyTime f encBits (encList NativeRowEmitter.finalEncoding) ∧
        ∀ x, (∀ r ∈ f x, ValidEncodedRow r) ∧ 0 < (f x).length ∧
          (P x → Yes (f x)) ∧ (¬ P x → No ε (f x)) := by
  refine ⟨⟨recognize,recognize_re,recognize_yes,recognize_no ε hε'⟩,?_⟩
  intro P hP
  obtain ⟨k₀,_,H⟩ := actual_quadratic_trilinear ε hε
  obtain ⟨r,_,hr,hH,_⟩ := re_halts_fixed_bits hP
  refine ⟨fixedCompiler k₀ ∘ r,(all_counts_polytime k₀).comp hr,?_⟩
  intro x
  obtain ⟨hv,hn,hy,hno⟩ := H k₀ (le_refl _) (r x)
  refine ⟨hv,?_,fun hx => hy ((hH x).mpr hx),fun hx => (hno (fun hh => hx ((hH x).mp hh))).2⟩
  obtain ⟨i⟩ := hn
  simpa [Decoded] using Nat.zero_lt_of_lt i.isLt

#print axioms recognize_re
#print axioms recognize_yes
#print axioms accepted_exact_trace
#print axioms recognize_no
#print axioms trace_re_complete
end
end HaltingLCS.NativeRevisionTraceREComplete
