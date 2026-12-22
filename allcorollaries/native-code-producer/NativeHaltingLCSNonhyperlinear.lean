import NativeGroupGameSupport
import NativeGroupSV

set_option autoImplicit false

namespace HaltingLCS.NativeHaltingLCSSpecification
open Papers.LowTotalDegree.BCSHalting NonhyperlinearWireGroup
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)
open NativeGroupGameSupport (equation code support accept_eq)
open QuantumParallelRepetition (entangledValue)
open TracialMatrixQuotient
open NonhyperlinearSVGerms
open NonhyperlinearCommutingValue (commutingValue)
open SampledComparisonGame (Answer)

def KillsMarked (L : List FinalWord) : Prop :=
  ∀ (ι : Type) (ω : Filter ι) (dim : ι → ℕ) (φ : SolutionGroup (groupRows L) →* UQ ω dim),
    φ (marked (groupRows L)) = 1

theorem not_hyperlinear_of_mark (L : List FinalWord)
    (hj : marked (groupRows L) ≠ 1) (hk : KillsMarked L)
    (ι : Type) (ω : Ultrafilter ι) (dim : ι → ℕ)
    (φ : SolutionGroup (groupRows L) →* UQ (ω : Filter ι) dim) :
    ¬ Function.Injective φ := by
  intro h
  apply hj
  apply h
  rw [map_one]
  exact hk ι ω dim φ

/-- The actual unmodified compiler has a nonhalting output with attained
commuting value one and entangled value at most 0.9135. Its finitely
presented solution group has nontrivial J annihilated in all finite-unitary
metric ultraproducts. -/
theorem nonhyperlinear_corollary :
    ∃ (f : RawInput → List FinalWord) (p : RawInput), Correct f ∧ ¬ halts p ∧
    let L := f p
    marked (groupRows L) ≠ 1 ∧ KillsMarked L ∧
    Finite (Gen (groupRows L)) ∧
    ∃ N : Nonempty (Fin (Decoded L).length), let _ := N
    let G := NativeFinalListGame.game (Decoded L)
    entangledValue G ≤ (9135 / 10000 : ℝ) ∧ commutingValue.{0} G = 1 ∧
    ∃ S : NonhyperlinearMeasurements.Strategy (Fin (Decoded L).length)
      (NativeFinalListGame.Variable (Decoded L)) Answer Bool (SolutionGroup (groupRows L)),
      NonhyperlinearMeasurements.winProbability G S = 1 := by
  obtain ⟨f,p,hf,hn,hJ,N,hgap⟩ := compiled_mark_survives_gap
  let L := f p
  let _ := N
  let G := NativeFinalListGame.game (Decoded L)
  have hv : ∀ r ∈ L, NativeFinalListGame.ValidEncodedRow r := (hf.2 p).1
  have hk : KillsMarked L := by
    intro ι ω dim φ
    by_contra hnot
    have h1 := NativeGroupSV.value_one_if_separates_indexed ω dim (groupRows L) φ G
      (equation L) (code L) (support L hv) (accept_eq L hv) hnot
    change entangledValue G ≤ (9135 / 10000 : ℝ) at hgap
    rw [h1] at hgap
    norm_num at hgap
  obtain ⟨S,hperfect⟩ := NativeGroupCommuting.perfectIndexed (groupRows L) hJ G
    (equation L) (code L) (support L hv) (accept_eq L hv)
  exact ⟨f,p,hf,hn,hJ,hk,finite_gen _,N,hgap,
    NonhyperlinearCommutingValue.commutingValue_eq_one_of_perfect G S hperfect,S,hperfect⟩

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.nonhyperlinear_corollary
#print axioms HaltingLCS.NativeHaltingLCSSpecification.not_hyperlinear_of_mark
