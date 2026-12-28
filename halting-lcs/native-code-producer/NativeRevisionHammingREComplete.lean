import NativeRevisionGroupActualGrowthBridge
import NativeRevisionConsequencesActualHamming
import NativeCorollaryBinaryLanguage

/-! The upper RE inclusion for the explicit permutation-equation promise:
recognize the ordinary finite solution-group marker certificate on every
valid serialized input. The negative case imposes no order or commutation
conditions. The lower inclusion uses the actual revised quadratic emitter. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace HaltingLCS.NativeRevisionHammingREComplete

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting HaltingMarkerRepresentation
open NativeRevisionGroupSplit NativeRevisionGroupSplit.Search
open NativeRevisionGroupFinalWire (wire wire_rec wire_valid)
open NativeRevisionGroupActualGrowth (positive_wire no_group_from_hamming_general)
open NativeRevisionConsequencesActualHamming
open NativeRevisionConsequencesTraceHammingMatrix
open NativeRevisionQuadraticFinal NativeRevisionCompilerAssembly
open NativeHaltingLCSSpecification (Decoded halts)
open NativeActualRootPackets (RawInput encRaw)
open NativeRowSyntax (FinalWord)
open NativeFinalListGame (ValidEncodedRow)
open ExplicitCompiler (Name)
open OrderedEmitValue (literalNameAt)
open NativeCorollaryCommunication
open scoped BigOperators
noncomputable section

def Yes (L : List FinalWord) : Prop :=
  let out := Decoded L
  ∃ (N : Type) (_ : Fintype N) (_ : Nonempty N)
    (P : Name → Equiv.Perm N) (J : Equiv.Perm N),
    J * J = 1 ∧ (∀ x, J x ≠ x) ∧
    (∀ v, P v * P v = 1) ∧ (∀ v, Commute (P v) J) ∧
    (∀ (i : Fin out.length) s t,
      Commute (P (literalNameAt (out[i.val]'i.isLt) s))
        (P (literalNameAt (out[i.val]'i.isLt) t))) ∧
    ∀ i : Fin out.length, P (out[i.val]'i.isLt).a *
      (P (out[i.val]'i.isLt).b * P (out[i.val]'i.isLt).c) =
        if (out[i.val]'i.isLt).rhs then J else 1

def No (ε : ℝ) (L : List FinalWord) : Prop :=
  let out := Decoded L
  ∀ {N : Type} [Fintype N] [Nonempty N] (A : Name → Equiv.Perm N) (J : Equiv.Perm N),
    hamming 1 J / 2 - ε ≤ ∑ i : Fin out.length, (out.length : ℝ)⁻¹ *
      hamming (A (out[i.val]'i.isLt).a * (A (out[i.val]'i.isLt).b * A (out[i.val]'i.isLt).c))
        (if (out[i.val]'i.isLt).rhs then J else 1)

/-- Distinct finite-group elements disagree at every point of the regular
action. Hence the permutation gap bounds the fraction of whole equations
that fail for arbitrary finite-group assignments. -/
theorem regular_hamming_ite {Q : Type} [Fintype Q] [Group Q] [DecidableEq Q] (x y : Q) :
    hamming (leftRegular x) (leftRegular y) = if x = y then 0 else 1 := by
  classical
  by_cases h : x = y
  · subst y
    simp [hamming]
  · have hne (q : Q) : leftRegular x q ≠ leftRegular y q := by
      intro he
      apply h
      change x * q = y * q at he
      exact mul_right_cancel he
    have hc : (Fintype.card Q : ℝ) ≠ 0 := by positivity
    simp [hamming,hne,h,hc]

theorem whole_group_failure {ε : ℝ} {L : List FinalWord} (h : No ε L)
    {Q : Type} [Fintype Q] [Group Q] [DecidableEq Q] (P : Name → Q) (J : Q) (hJ : J ≠ 1) :
    let out := Decoded L
    1 / 2 - ε ≤
      ∑ i : Fin out.length, (out.length : ℝ)⁻¹ *
        (if P (out[i.val]'i.isLt).a * (P (out[i.val]'i.isLt).b * P (out[i.val]'i.isLt).c) =
            (if (out[i.val]'i.isLt).rhs then J else 1) then (0 : ℝ) else 1) := by
  classical
  let out := Decoded L
  have hh := h (leftRegular ∘ P) (leftRegular J)
  rw [NativeRevisionGroupActualGrowth.exact_regular_hamming J hJ] at hh
  change 1 / 2 - ε ≤
    ∑ i : Fin out.length, (out.length : ℝ)⁻¹ *
      hamming ((leftRegular (P (out[i.val]'i.isLt).a)) *
          (leftRegular (P (out[i.val]'i.isLt).b) * leftRegular (P (out[i.val]'i.isLt).c)))
        (if (out[i.val]'i.isLt).rhs then leftRegular J else 1) at hh
  have he (i : Fin out.length) :
      hamming ((leftRegular (P (out[i.val]'i.isLt).a)) *
          (leftRegular (P (out[i.val]'i.isLt).b) * leftRegular (P (out[i.val]'i.isLt).c)))
        (if (out[i.val]'i.isLt).rhs then leftRegular J else 1) =
      if P (out[i.val]'i.isLt).a * (P (out[i.val]'i.isLt).b * P (out[i.val]'i.isLt).c) =
          (if (out[i.val]'i.isLt).rhs then J else 1) then 0 else 1 := by
    rw [← map_mul,← map_mul]
    split <;> simp_all only [← map_one leftRegular, regular_hamming_ite]
  simpa only [he] using hh

def recognize (L : List FinalWord) : Prop := AcceptsRaw (wire L)

theorem recognize_re : REPred recognize :=
  Partrec.comp acceptsRaw_re wire_rec.to_comp

theorem recognize_yes (L : List FinalWord) (h : Yes L) : recognize L := by
  obtain ⟨N,hN,hne,P,J,hJ,hfree,hS,hC,hRow,hProd⟩ := h
  let : Fintype N := hN
  let : Nonempty N := hne
  exact (accepts_iff_raw_quotient (wire_valid L)).mpr
    (positive_wire L P J hJ hfree hS hC hRow hProd)

theorem recognize_no (ε : ℝ) (hε : ε < 1/2) (L : List FinalWord)
    (hv : ∀ r ∈ L, ValidEncodedRow r) (h : No ε L) : ¬ recognize L :=
  no_group_from_hamming_general L hv ε hε h

/-- The exact permutation-equation promise is RE-complete under
polynomial-time reductions on explicit serialized rows. -/
theorem hamming_re_complete (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/2) :
    (∃ C : List FinalWord → Prop, REPred C ∧
      (∀ L, Yes L → C L) ∧
      (∀ L, (∀ r ∈ L, ValidEncodedRow r) → No ε L → ¬ C L)) ∧
    ∀ P : List Bool → Prop, REPred P →
      ∃ f : List Bool → List FinalWord,
        ComputableInPolyTime f encBits (encList NativeRowEmitter.finalEncoding) ∧
        ∀ x, (∀ r ∈ f x, ValidEncodedRow r) ∧
          (P x → Yes (f x)) ∧ (¬ P x → No ε (f x)) := by
  refine ⟨⟨recognize,recognize_re,recognize_yes,recognize_no ε hε'⟩,?_⟩
  intro P hP
  obtain ⟨k₁,_,H₁⟩ := theorem_1_revised
  obtain ⟨k₂,_,H₂⟩ := actual_quadratic_hamming ε hε
  let k := max k₁ k₂
  have h₁ := H₁ k (le_max_left _ _)
  have h₂ := H₂ k (le_max_right _ _)
  obtain ⟨r,_,hr,hH,_⟩ := re_halts_fixed_bits hP
  refine ⟨fixedCompiler k ∘ r,h₁.1.comp hr,?_⟩
  intro x
  have hv := (h₁.2 (r x)).1
  obtain ⟨N,hY,hN⟩ := h₂ (r x)
  refine ⟨hv,?_,?_⟩
  · intro hx
    obtain ⟨d,hd,A,J,hJ,hfree,hS,hC,hRow,hProd⟩ := hY ((hH x).mpr hx)
    let hne : Nonempty (Fin d × Bool) := ⟨(⟨0,hd⟩,false)⟩
    exact ⟨Fin d × Bool,inferInstance,hne,A,J,hJ,hfree,hS,hC,hRow,hProd⟩
  · intro hx
    exact hN (fun hh => hx ((hH x).mp hh))

#print axioms regular_hamming_ite
#print axioms whole_group_failure
#print axioms recognize_re
#print axioms recognize_yes
#print axioms recognize_no
#print axioms hamming_re_complete
end
end HaltingLCS.NativeRevisionHammingREComplete
