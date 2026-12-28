import NativeRevisionConsequencesActualQC
import NativeGroupSV

/-! The last sentence of the standalone2 commuting-promise corollary:
for every nonhalting input to the polynomial self-code reduction, the
actual quadratic compiler's finitely presented group has a nontrivial
marker killed by every homomorphism into finite-unitary metric
ultraproducts. This also yields the separate non-hyperlinearity corollary. -/
set_option autoImplicit false
set_option maxRecDepth 4500
namespace HaltingLCS.NativeRevisionConsequencesActualQC
open Nat.Partrec (Code)
open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets (RawInput encRaw)
open NativeRowSyntax (FinalWord)
open Papers.LowTotalDegree.BCSHalting NonhyperlinearWireGroup
open TracialMatrixQuotient
open NonhyperlinearSVGerms
open QuantumParallelRepetition (entangledValue)
open NonhyperlinearCommutingValue (commutingValue)
open NativeGroupGameSupport (equation code support accept_eq)
open SampledComparisonGame (Answer)
open NativeHaltingLCSSpecification
open NativeRevisionQuadraticFinal

def KillsMarker (L : List FinalWord) : Prop :=
  ∀ (ι : Type) (ω : Filter ι) (dim : ι → ℕ) (φ : SolutionGroup (groupRows L) →* UQ ω dim),
    φ (marked (groupRows L)) = 1

theorem standalone2_every_nonhalting_group :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∃ c : Code,
      let f : RawInput → List FinalWord := fun p =>
        fixedCompiler k (Encodable.encode c,Nat.pair p.1 p.2)
      ComputableInPolyTime f encRaw (encList NativeRowEmitter.finalEncoding) ∧
      ∀ p, (∀ r ∈ f p, NativeFinalListGame.ValidEncodedRow r) ∧
        marked (groupRows (f p)) ≠ 1 ∧ Finite (Gen (groupRows (f p))) ∧
        ∃ N : Nonempty (Fin (Decoded (f p)).length), let _ := N
        let G := NativeFinalListGame.game (Decoded (f p))
        (halts p → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f p)) d)) ∧
        (¬ halts p → entangledValue G ≤ (9135/10000 : ℝ) ∧ KillsMarker (f p)) ∧
        commutingValue.{0} G = 1 ∧
        ∃ S : NonhyperlinearMeasurements.Strategy (Fin (Decoded (f p)).length)
          (NativeFinalListGame.Variable (Decoded (f p))) Answer Bool (SolutionGroup (groupRows (f p))),
          NonhyperlinearMeasurements.winProbability G S = 1 := by
  obtain ⟨k₀,hk₀,H⟩ := linmip_halting
  refine ⟨k₀,hk₀,?_⟩
  intro k hk
  let P : ℕ → Prop := fun n => halts (Nat.unpair n)
  have hP : REPred P := Partrec.comp halts_re Computable.unpair
  obtain ⟨c,hc⟩ := re_fixed_commuting_promise hP (fixedCompiler k) (H k hk)
  let g : RawInput → RawInput := fun p => (Encodable.encode c,Nat.pair p.1 p.2)
  have hg : ComputableInPolyTime g encRaw encRaw :=
    (ComputableInPolyTime.const (Encodable.encode c)).prod
      (NativeWindowEnumeration.binaryPair (fst encNat encNat) (snd encNat encNat))
  refine ⟨c,(H k hk).1.comp hg, fun p => ?_⟩
  obtain ⟨hv,N,hy,hno⟩ := (H k hk).2 (g p)
  let _ := N
  let L := fixedCompiler k (g p)
  let G := NativeFinalListGame.game (Decoded L)
  have he : halts (g p) ↔ halts p := by
    simpa [g,P,Nat.unpair_pair] using (hc (Nat.pair p.1 p.2)).1
  have hj : marked (groupRows L) ≠ 1 := (hc (Nat.pair p.1 p.2)).2
  obtain ⟨S,hperfect⟩ := NativeGroupCommuting.perfectIndexed (groupRows L) hj G
    (equation L) (code L) (support L hv) (accept_eq L hv)
  refine ⟨hv,hj,finite_gen _,N,fun hn => hy (he.mpr hn),?_,
    NonhyperlinearCommutingValue.commutingValue_eq_one_of_perfect G S hperfect,S,hperfect⟩
  intro hn
  have hgap := hno (hn ∘ he.mp)
  refine ⟨hgap,?_⟩
  intro ι ω dim φ
  by_contra hnot
  have h1 := NativeGroupSV.value_one_if_separates_indexed ω dim (groupRows L) φ G
    (equation L) (code L) (support L hv) (accept_eq L hv) hnot
  change entangledValue G ≤ (9135/10000 : ℝ) at hgap
  rw [h1] at hgap
  norm_num at hgap

/-- The separate existential corollary is on an output of the original
fixed quadratic compiler itself, not a different reduction. -/
theorem standalone2_group_corollary :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∃ p : RawInput, ¬ halts p ∧
      let L := fixedCompiler k p
      marked (groupRows L) ≠ 1 ∧ KillsMarker L ∧ Finite (Gen (groupRows L)) ∧
      ∃ N : Nonempty (Fin (Decoded L).length), let _ := N
      let G := NativeFinalListGame.game (Decoded L)
      entangledValue G ≤ (9135/10000 : ℝ) ∧ commutingValue.{0} G = 1 ∧
      ∃ S : NonhyperlinearMeasurements.Strategy (Fin (Decoded L).length)
        (NativeFinalListGame.Variable (Decoded L)) Answer Bool (SolutionGroup (groupRows L)),
        NonhyperlinearMeasurements.winProbability G S = 1 := by
  obtain ⟨k₀,h₀,H⟩ := linmip_halting
  refine ⟨k₀,h₀,?_⟩
  intro k hk
  have hFalse : REPred (fun _ : ℕ => False) := by
    exact (Partrec.none : Partrec (fun _ : ℕ => @Part.none ℕ)).dom_re.of_eq (fun _ => by simp)
  obtain ⟨c,hc⟩ := re_fixed_commuting_promise hFalse (fixedCompiler k) (H k hk)
  let p : RawInput := (Encodable.encode c,0)
  let L := fixedCompiler k p
  have hn : ¬ halts p := fun h => (hc 0).1.mp h
  have hj : marked (groupRows L) ≠ 1 := (hc 0).2
  obtain ⟨hv,N,_,hno⟩ := (H k hk).2 p
  let _ := N
  let G := NativeFinalListGame.game (Decoded L)
  have hgap := hno hn
  have hkill : KillsMarker L := by
    intro ι ω dim φ
    by_contra hnot
    have h1 := NativeGroupSV.value_one_if_separates_indexed ω dim (groupRows L) φ G
      (equation L) (code L) (support L hv) (accept_eq L hv) hnot
    change entangledValue G ≤ (9135/10000 : ℝ) at hgap
    rw [h1] at hgap
    norm_num at hgap
  obtain ⟨S,hS⟩ := NativeGroupCommuting.perfectIndexed (groupRows L) hj G
    (equation L) (code L) (support L hv) (accept_eq L hv)
  exact ⟨p,hn,hj,hkill,finite_gen _,N,hgap,
    NonhyperlinearCommutingValue.commutingValue_eq_one_of_perfect G S hS,S,hS⟩

theorem no_hyperlinear_embedding (L : List FinalWord)
    (hj : marked (groupRows L) ≠ 1) (hk : KillsMarker L)
    (ι : Type) (ω : Ultrafilter ι) (dim : ι → ℕ)
    (φ : SolutionGroup (groupRows L) →* UQ (ω : Filter ι) dim) : ¬ Function.Injective φ := by
  intro h
  apply hj
  apply h
  rw [map_one]
  exact hk ι ω dim φ

end HaltingLCS.NativeRevisionConsequencesActualQC
#print axioms HaltingLCS.NativeRevisionConsequencesActualQC.standalone2_every_nonhalting_group
#print axioms HaltingLCS.NativeRevisionConsequencesActualQC.no_hyperlinear_embedding
#print axioms HaltingLCS.NativeRevisionConsequencesActualQC.standalone2_group_corollary
