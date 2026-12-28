import NativeRevisionGroupFinalWire
import NativeRevisionConsequencesActualHammingNegative
import NativeRevisionGroupBoundedSearch

/-! Eventual growth of exact finite group order and marked permutation
degree for the actual explicit quadratic ternary lists. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeRevisionGroupActualGrowth
open NativeRevisionGroupSplit (Wire WireValid ev letter quotient_assignment assignment_quotient finiteQuotient)
open NativeRevisionGroupSplit.Search
open NativeRevisionGroupFinalWire (wire wire_rec wire_valid nameOrdinal extract_triples satisfy_relators)
open NativeRevisionQuadraticFinal
open NativeRevisionCompilerAssembly
open NativeHaltingLCSSpecification
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord NameWord encodeName)
open NativeFinalListGame (decodeName decode ValidEncodedRow)
open ExplicitCompiler (Name)
open OrderedEmitValue (literalNameAt)
open Papers.LowTotalDegree.BCSHalting HaltingMarkerRepresentation
open NativeRevisionConsequencesTraceHammingMatrix
open Nat.Partrec (Code)
open scoped BigOperators
noncomputable section

def fromAssignment {Q : Type} [Group Q] (P : Name → Q) (J : Q) : ℕ → Q
  | 0 => J
  | n+1 => ((Encodable.decode (α := NameWord) n).map (P ∘ decodeName)).getD 1

@[simp] theorem fromAssignment_zero {Q : Type} [Group Q] (P : Name → Q) (J : Q) :
    fromAssignment P J 0 = J := rfl

@[simp] theorem fromAssignment_name {Q : Type} [Group Q] (P : Name → Q) (J : Q)
    (v : NameWord) : fromAssignment P J (nameOrdinal v) = P (decodeName v) := by
  change ((Encodable.decode (α := NameWord) (Encodable.encode v)).map (P ∘ decodeName)).getD 1 = _
  rw [Encodable.encodek]
  rfl

theorem encode_decode_valid (r : FinalWord) (h : ValidEncodedRow r) :
    encodeName (decodeName r.1) = r.1 ∧
      encodeName (decodeName r.2.1) = r.2.1 ∧
      encodeName (decodeName r.2.2.1) = r.2.2.1 := by
  rcases h with ⟨h0,h1,h2⟩
  simp [decodeName,encodeName,h0,h1,h2]
  exact ⟨Prod.ext h0.symm rfl,Prod.ext h1.symm rfl,Prod.ext h2.symm rfl⟩

theorem exact_regular_hamming {Q : Type} [Fintype Q] [Group Q] (J : Q) (hJ : J ≠ 1) :
    hamming (1 : Equiv.Perm Q) (leftRegular J) = 1 := by
  classical
  have hfix (x : Q) : x ≠ leftRegular J x := by
    intro h
    apply hJ
    change x = J * x at h
    exact mul_right_cancel (h.symm.trans (one_mul x).symm)
  have hn : (Fintype.card Q : ℝ) ≠ 0 := by positivity
  simp [hamming,hfix,hn]

theorem no_group_from_hamming_general (L : List FinalWord) (hv : ∀ r ∈ L, ValidEncodedRow r)
    (ε : ℝ) (hε : ε < 1/2)
    (hNo : ∀ {N : Type} [Fintype N] [Nonempty N] (P : Name → Equiv.Perm N) (J : Equiv.Perm N),
      hamming 1 J / 2 - ε ≤
        ∑ i : Fin (Decoded L).length, ((Decoded L).length : ℝ)⁻¹ *
          hamming (P ((Decoded L)[i.val]'i.isLt).a *
            (P ((Decoded L)[i.val]'i.isLt).b * P ((Decoded L)[i.val]'i.isLt).c))
            (if ((Decoded L)[i.val]'i.isLt).rhs then J else 1)) :
    ¬ AcceptsRaw (wire L) := by
  intro ha
  obtain ⟨Q,hQ,hF,f,_,hf⟩ := (accepts_iff_raw_quotient (wire_valid L)).mp ha
  let : Group Q := hQ
  let : Finite Q := hF
  let : Fintype Q := Fintype.ofFinite Q
  let u : ℕ → Q := fun a => f (PresentedGroup.of a)
  obtain ⟨hR,hM⟩ := quotient_assignment (wire L).2.1 (wire L).2.2 f hf
  have hJ : u 0 ≠ 1 := by simpa [wire,ev,letter,u] using hM
  let P : Name → Equiv.Perm Q := fun v => leftRegular (u (nameOrdinal (encodeName v)))
  have hh := hNo P (leftRegular (u 0))
  rw [exact_regular_hamming _ hJ] at hh
  have hzero (i : Fin (Decoded L).length) :
      hamming (P ((Decoded L)[i.val]'i.isLt).a *
            (P ((Decoded L)[i.val]'i.isLt).b * P ((Decoded L)[i.val]'i.isLt).c))
            (if ((Decoded L)[i.val]'i.isLt).rhs then leftRegular (u 0) else 1) = 0 := by
    let r := L[i.val]'(by simpa [Decoded] using i.isLt)
    have hr : r ∈ L := List.getElem_mem _
    have hd : (Decoded L)[i.val]'i.isLt = decode r := by simp [Decoded,r]
    have ⟨ha,hb,hc⟩ := encode_decode_valid r (hv r hr)
    rw [hd]
    have he := extract_triples L u hR r hr
    have hp : P (decode r).a * (P (decode r).b * P (decode r).c) =
        if (decode r).rhs then leftRegular (u 0) else 1 := by
      simp only [decode,P,ha,hb,hc]
      rw [← map_mul,← map_mul,← mul_assoc,he]
      split <;> simp_all
    rw [hp]
    simp [hamming]
  simp_rw [hzero,mul_zero,Finset.sum_const_zero] at hh
  linarith

theorem no_group_from_hamming (L : List FinalWord) (hv : ∀ r ∈ L, ValidEncodedRow r)
    (_hε : (1/4 : ℝ) < 1/2)
    (hNo : ∀ {N : Type} [Fintype N] [Nonempty N] (P : Name → Equiv.Perm N) (J : Equiv.Perm N),
      hamming 1 J / 2 - (1/4 : ℝ) ≤
        ∑ i : Fin (Decoded L).length, ((Decoded L).length : ℝ)⁻¹ *
          hamming (P ((Decoded L)[i.val]'i.isLt).a *
            (P ((Decoded L)[i.val]'i.isLt).b * P ((Decoded L)[i.val]'i.isLt).c))
            (if ((Decoded L)[i.val]'i.isLt).rhs then J else 1)) :
    ¬ AcceptsRaw (wire L) := by
  exact no_group_from_hamming_general L hv (1/4) _hε hNo

/-- Any exact group solution of the decoded rows gives a relator
assignment of the computable ordinary solution presentation. -/
theorem exact_solution_wire (L : List FinalWord) {Q : Type} [Group Q]
    (P : Name → Q) (J : Q)
    (hJ : J*J=1)
    (hS : ∀ v, P v * P v = 1) (hC : ∀ v, Commute (P v) J)
    (hRow : ∀ (i : Fin (Decoded L).length) s t,
      Commute (P (literalNameAt ((Decoded L)[i.val]'i.isLt) s))
        (P (literalNameAt ((Decoded L)[i.val]'i.isLt) t)))
    (hP : ∀ i : Fin (Decoded L).length,
      P ((Decoded L)[i.val]'i.isLt).a * P ((Decoded L)[i.val]'i.isLt).b *
        P ((Decoded L)[i.val]'i.isLt).c = if ((Decoded L)[i.val]'i.isLt).rhs then J else 1) :
    ∀ w ∈ (wire L).2.1, ev (fromAssignment P J) w = 1 := by
  let u := fromAssignment P J
  apply satisfy_relators L u
  · exact hJ
  · intro v
    simpa [u] using hS (decodeName v)
  · intro v
    simpa [u] using hC (decodeName v)
  · intro r hr
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    let i' : Fin (Decoded L).length := ⟨i.val,by simp [Decoded]⟩
    have h : (Decoded L)[i'.val]'i'.isLt = decode r := by
      simp [Decoded,i',← hi]
    refine ⟨?_,?_,?_⟩
    · simpa [u,h,literalNameAt,decode] using hRow i' 0 1
    · simpa [u,h,literalNameAt,decode] using hRow i' 0 2
    · simpa [u,h,literalNameAt,decode] using hRow i' 1 2
  · intro r hr
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    let i' : Fin (Decoded L).length := ⟨i.val,by simp [Decoded]⟩
    have h : (Decoded L)[i'.val]'i'.isLt = decode r := by
      simp [Decoded,i',← hi]
    simpa [u,h,decode] using hP i'
/-- Positive exact permutation families from the actual trace construction
give ordinary solution-group finite quotients and fixed-point-free marked
permutation witnesses on the precise serialized list. -/
theorem positive_wire (L : List FinalWord) {N : Type} [Fintype N] [Nonempty N]
    (P : Name → Equiv.Perm N) (J : Equiv.Perm N)
    (hJ : J*J=1) (hfree : ∀ x, J x ≠ x)
    (hS : ∀ v, P v * P v = 1) (hC : ∀ v, Commute (P v) J)
    (hRow : ∀ (i : Fin (Decoded L).length) s t,
      Commute (P (literalNameAt ((Decoded L)[i.val]'i.isLt) s))
        (P (literalNameAt ((Decoded L)[i.val]'i.isLt) t)))
    (hP : ∀ i : Fin (Decoded L).length,
      P ((Decoded L)[i.val]'i.isLt).a * P ((Decoded L)[i.val]'i.isLt).b *
        P ((Decoded L)[i.val]'i.isLt).c = if ((Decoded L)[i.val]'i.isLt).rhs then J else 1) :
    finiteQuotient (wire L).2.1 (wire L).2.2 := by
  apply assignment_quotient _ _ (fromAssignment P J)
    (exact_solution_wire L P J hJ hS hC hRow hP)
  intro h
  have he : J = 1 := by simpa [wire,ev,letter] using h
  exact hfree (Classical.choice (inferInstance : Nonempty N)) (by rw [he]; rfl)


#print axioms no_group_from_hamming_general
#print axioms no_group_from_hamming
#print axioms exact_solution_wire
#print axioms positive_wire
end
end HaltingLCS.NativeRevisionGroupActualGrowth
