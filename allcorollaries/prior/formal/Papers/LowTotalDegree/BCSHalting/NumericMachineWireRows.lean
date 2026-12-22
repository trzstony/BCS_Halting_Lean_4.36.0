module

public import Papers.LowTotalDegree.BCSHalting.NumericComparisonShift
public import Papers.LowTotalDegree.BCSHalting.NumericLocalAddresses
public import Papers.LowTotalDegree.BCSHalting.NumericVerifierMass
public import Papers.LowTotalDegree.BCSHalting.MachineNumericCopies
public import Papers.LowTotalDegree.BCSHalting.NumericTypedWire
public import Papers.LowTotalDegree.BCSHalting.NumericMachineWireData

/-! The entire ordered exact machine wire table, using only numeric labels,
a Boolean parity and a total code for each rational mass. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericMachineWireRows

open Primrec Encodable Turing
open NumericComparisonParity (X Y D)
open NumericComparisonSimpleLabels (cmpFirst cmpThird cmpFirst_exact cmpThird_exact
  tapeParity tapeParity_exact)
open NumericComparisonShift (cmpSecond cmpSecond_exact)
open NumericLocalAddresses (leftLocal rightLocal leftLocal_exact rightLocal_exact)
open NumericVerifierIndices
open NumericVerifierMass (tapeMass tapeMass_exact choose choose_left choose_right)
open NumericWireCode
open NumericRepetitionCount NumericRepeatedLayout
open RationalComparisonRows VerifierWireFormat PrimitiveGaussianCodes
open PrecisionMachineChecks (checks)
open MatrixMachineVerifier

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 850 in
theorem tapeVar_exact_at (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) (r b : ℕ)
    (hSched : copies n k hk M C u = r) (hr : 0 < r)
    (hb : ∀ x, (D n k hk M u r).width x ≤ b)
    (i : SerializedRevisedVerifier.Index (F := F) (b := b) (D n k hk M u r))
    (s : Fin 3) :
    tapeVar e n k hk M C ((u, s.val), NumericTypedWire.index e (D n k hk M u r) i) =
      NumericTypedWire.label e T (D n k hk M u r) hb hr i s := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let P := D n k hk M u r
  rcases i with (a | a | a)
  · rw [NumericTypedWire.index_comp]
    change tapeVar e n k hk M C ((u, s.val), BaseLayoutNumericCodes.left (encode a)) =
      encode ((eqRow T P hb a).1 s)
    simp only [tapeVar, choose_left]
    fin_cases s
    · exact cmpFirst_exact e T n k hk M u r b hb a
    · exact cmpSecond_exact e T n k hk M u r b hb a
    · exact cmpThird_exact e T n k hk M u r b hb a
  · rw [NumericTypedWire.index_left]
    change tapeVar e n k hk M C
      ((u, s.val), BaseLayoutNumericCodes.right (BaseLayoutNumericCodes.left (encode a))) =
      encode (((RationalLocalRows.leftCode e P).row a).1 s)
    simp only [tapeVar, choose_right, choose_left]
    have h : (encode a).unpair.1 = encode a.1 := by
      rcases a with ⟨x,l,p⟩
      simp only [encode_sigma_val, Nat.unpair_pair]
    change leftLocal e (tupleWidth n k hk M (u, (encode a).unpair.1)) (encode a) s.val = _
    rw [h, tupleWidth_exact n k hk M u r a.1]
    exact leftLocal_exact e P a s
  · rw [NumericTypedWire.index_right]
    change tapeVar e n k hk M C
      ((u, s.val), BaseLayoutNumericCodes.right (BaseLayoutNumericCodes.right (encode a))) =
      encode (((RationalLocalRows.rightCode e P hr).row a).1 s)
    simp only [tapeVar, choose_right]
    rw [hSched]
    exact rightLocal_exact e P hr a s


set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 950 in
theorem numericRow_exact_at (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) (r : ℕ)
    (hSched : copies n k hk M C u = r) (hr : 0 < r)
    (hb : ∀ x, (D n k hk M u r).width x ≤ r * Fintype.card (Y n k hk M u))
    (i : SerializedRevisedVerifier.Index (F := F)
      (b := r * Fintype.card (Y n k hk M u)) (D n k hk M u r)) :
    realize (numericRow e T n k hk M C (u, NumericTypedWire.index e (D n k hk M u r) i)) =
      NumericTypedWire.wireRow e T (D n k hk M u r) hb hr i := by
  let P := D n k hk M u r
  let b := r * Fintype.card (Y n k hk M u)
  let j := NumericTypedWire.index e P i
  have hP : tapeParity e T n k hk M (u,j) =
      ((SerializedRevisedVerifier.code e T P hb hr).row i).2 :=
    tapeParity_exact e T n k hk M u r b hr hb i
  have hM : ratValue (tapeMass e n k hk M C (u,j)) =
      (SerializedRevisedVerifier.code e T P hb hr).mass i := by
    dsimp [j, P]
    subst r
    exact tapeMass_exact e T n k hk M C u hr hb i
  have hS := tapeVar_exact_at e T n k hk M C u r b hSched hr hb i
  rw [NumericTypedWire.wireRow_values]
  change WireRow.mk (tapeVar e n k hk M C ((u,0),j)) (tapeVar e n k hk M C ((u,1),j))
    (tapeVar e n k hk M C ((u,2),j)) (tapeParity e T n k hk M (u,j))
    (ratValue (tapeMass e n k hk M C (u,j))) = _
  have h₀ := hS 0
  have h₁ := hS 1
  have h₂ := hS 2
  change tapeVar e n k hk M C ((u,0),j) = _ at h₀
  change tapeVar e n k hk M C ((u,1),j) = _ at h₁
  change tapeVar e n k hk M C ((u,2),j) = _ at h₂
  rw [h₀, h₁, h₂, hP, hM]

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 950 in
set_option maxHeartbeats 300000 in
-- The dependent verifier indices require extra elaboration reductions.
theorem rows_exact (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) (hC : 0 < ratValue C) :
    (rows e T n k hk M C u).map realize = MachineNumericCopies.rows e T n k hk M u C hC := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let P := MatrixMachineBase.layout (n + 1) c M u
  let r := copies n k hk M C u
  let b := r * Fintype.card (Y n k hk M u)
  have hr : 0 < r := MachineNumericCopies.copies_pos n k hk M C u hC
  have hb : ∀ x, (D n k hk M u r).width x ≤ b := BaseToRevisedVerifier.repeatedWidth P
  change (rows e T n k hk M C u).map realize = ExecutableVerifierRows.serialize e T (D n k hk M u r)
    hb hr
  unfold rows
  rw [List.map_map, tapeIndexCodes_exact e n k hk M C u]
  exact NumericTypedWire.serialize_eq e T (D n k hk M u r) hb hr
    (fun j => realize (numericRow e T n k hk M C (u,j)))
    (numericRow_exact_at e T n k hk M C u r rfl hr hb)

theorem positiveRows_exact (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) (hC : 0 < ratValue C) :
    (positiveRows e T n k hk M C u).map realize =
      (MachineNumericCopies.rows e T n k hk M u C hC).filter (fun r => decide (0 < r.mass)) := by
  rw [← rows_exact e T n k hk M C u hC]
  exact map_positive_filter _

end Papers.LowTotalDegree.BCSHalting.NumericMachineWireRows
