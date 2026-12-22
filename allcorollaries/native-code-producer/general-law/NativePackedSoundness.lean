import NativeUniformSeparationIndex
import HaltingLCSLocalSoundness
import SerializerValue

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600
open scoped BigOperators Matrix.Norms.Frobenius

/-! The selected-basis native law supplies the exact support weights of
the ceiling-copy base game. Fidelity compares the packed array with
this native layout, never with a different detector's layout. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Filter Matrix Turing Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open QuantumParallelRepetition HaltingLCS.NormalizedTiling HaltingLCS.DesignatedCorner
open HaltingLCS.LocalWeighted HaltingLCS.SerializerValue HaltingLCS.OrderedEmitValue
open ExplicitCompiler
open HaltingLCS.LiteralTests (markerPair supportedWeight_sum distance_sq_eq)
open SlofstraSixRows (hsDistance)

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T r hr marks)

def nativeMarker : Word (JointName A.registry) :=
  [(.inl (.inr ⟨markerPair r hr,A.markIndex⟩),false)]

theorem nativeMarker_length : (nativeMarker A).length = 1 := rfl

theorem nativeMarker_value {G : Type} [Group G] (u : JointName A.registry → G) :
    value u (nativeMarker A) = u (.inl (.inr ⟨markerPair r hr,A.markIndex⟩)) := by
  simp [nativeMarker,value_cons,value_nil]

abbrev NativeRelators := ↥(Set.range (jointWord A.registry A.bases A.literal))

local instance : DecidableEq (JointName A.registry) := Classical.decEq _
local instance : DecidableEq (NativeRelators A) := Classical.decEq _
local instance : Fintype (NativeRelators A) := Fintype.ofFinite _

/-- The packed law keeps input row occurrences distinct. The single
fibre identity is checked before ceiling copying: each repeated input
word contributes its mass to exactly its native semantic support word. -/
structure NativeOccurrencePacket where
  count : ℕ
  relator : Fin count → NativeRelators A
  weight : Fin count → ℚ
  positive : ∀ i, 0 < weight i
  wordMass : ∀ a : NativeRelators A,
    (∑ i, if relator i = a then weight i else 0) =
      supportMass A.registry A.bases A.rational A.literal a

variable (P : NativeOccurrencePacket A)

def nativePresentationWord (i : Fin P.count) : Word (JointName A.registry) := (P.relator i).val

def nativePresentationWeight (i : Fin P.count) : ℚ := P.weight i

theorem nativePresentationWeight_pos (i : Fin P.count) :
    0 < nativePresentationWeight A P i := P.positive i

theorem nativePresentationWeight_total : ∑ i : Fin P.count, nativePresentationWeight A P i = 1 := by
  change ∑ i, P.weight i = _
  calc
    _ = ∑ i : Fin P.count, ∑ a : NativeRelators A, if P.relator i = a then P.weight i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = ∑ a : NativeRelators A, ∑ i : Fin P.count, if P.relator i = a then P.weight i else 0 :=
      Finset.sum_comm
    _ = _ := by
      simp_rw [P.wordMass]
      exact supportedWeight_sum _ _ (jointWeight_total A.registry A.bases A.rational)

theorem nativePresentationWord_length (i : Fin P.count) :
    (nativePresentationWord A P i).length ≤ 5 := by
  change (P.relator i).val.length ≤ 5
  obtain ⟨z,hz⟩ := (P.relator i).property
  rw [← hz]
  exact jointWord_length A.registry A.bases A.literal A.interpret z

/-- The native input occurrence weights, not the coalesced support
weights, determine every ceiling copy and all private row names. -/
def nativeBaseLayout : BaseGame.Layout
    (uniformRow (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P))
    (GlobalVar (nativePresentationWord A P) (nativeMarker A)) :=
  uniformLayout (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P)

local instance : Nonempty (uniformRow (nativePresentationWord A P) (nativeMarker A)
    (nativePresentationWeight A P)) :=
  uniformRowNonempty _ _ _ (nativePresentationWeight_pos A P)

def nativeBaseGame := BaseGame.game (nativeBaseLayout A P)

theorem native_jointMean_as_squared_relators {D : Type} [Fintype D] [DecidableEq D]
    (u : JointName A.registry → unitary (Matrix D D ℂ)) :
    jointMean A.registry A.bases A.rational A.literal u =
      ∑ i : Fin P.count, (nativePresentationWeight A P i : ℝ) *
        hsDistance (value u (nativePresentationWord A P i)) 1 ^ 2 := by
  have hMass (a : NativeRelators A) :
      (supportMass A.registry A.bases A.rational A.literal a : ℝ) =
        ∑ i : Fin P.count, if P.relator i = a then (P.weight i : ℝ) else 0 := by
    rw [← P.wordMass a, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : P.relator i = a <;> simp [h]
  calc
    _ = ∑ a : NativeRelators A, (∑ i : Fin P.count,
        if P.relator i = a then (P.weight i : ℝ) else 0) * hsDistance (value u a.val) 1 ^ 2 := by
      unfold jointMean
      apply Finset.sum_congr rfl
      intro a _
      rw [hMass]
      congr 1
      exact (distance_sq_eq (value u a.val) 1).symm
    _ = ∑ i : Fin P.count, ∑ a : NativeRelators A,
        (if P.relator i = a then (P.weight i : ℝ) else 0) * hsDistance (value u a.val) 1 ^ 2 := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [nativePresentationWord, nativePresentationWeight, ite_mul]

def NativeAssignmentGap (δ : ℝ) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (u : JointName A.registry → unitary (Matrix D D ℂ)),
    1/2 ≤ hsDistance (u (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1 →
    δ ≤ jointMean A.registry A.bases A.rational A.literal u

theorem nativeMeanSeparation_from_assignment_gap (δ : ℝ) (hSep : NativeAssignmentGap A δ) :
    MeanSeparation (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P) δ := by
  intro m N hN U hM
  obtain ⟨i,hi⟩ := hN
  let : Nonempty ↥N := ⟨⟨i,hi⟩⟩
  rw [← native_jointMean_as_squared_relators A P U]
  exact hSep U ((nativeMarker_value A U) ▸ hM)

theorem native_base_value_gap (δ : ℝ) (hδ : 0 < δ) (hSep : NativeAssignmentGap A δ) :
    0 < localGap (uniformBound 5) δ / 2 ∧
      entangledValue (nativeBaseGame A P) ≤ 1 - localGap (uniformBound 5) δ / 2 := by
  have h := local_uniform_soundness (nativePresentationWord A P) (nativeMarker A)
    (nativePresentationWeight A P) (nativePresentationWeight_pos A P) (nativePresentationWeight_total A P)
    δ hδ (nativeMeanSeparation_from_assignment_gap A P δ hSep) 5 (nativePresentationWord_length A P)
    ((nativeMarker_length A).le.trans (by decide : 1 ≤ 5))
  exact ⟨div_pos h.1 (by norm_num),h.2.2⟩

theorem uniform_native_nonhalting_base_gap (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ gap : ℝ, 0 < gap ∧
      ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ (law : NativeLiteralLaw (compiledTiles M input) r hr (compiledMarks M input))
          (packet : NativeOccurrencePacket law), gap ≤ 1 - entangledValue (nativeBaseGame law packet) := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_native_nonhalting_on_finite_indices hRank hPeriodic
  let gap := localGap (uniformBound 5) δ / 2
  refine ⟨gap,div_pos (localGap_pos _ (uniformBound_positive 5) δ hδ) (by norm_num),?_⟩
  intro Γ Λ _ _ _ _ _ _ _ _ M input hn law packet
  have h := (native_base_value_gap law packet δ hδ
    (fun u hu => hSep M input hn law u hu)).2
  change entangledValue (nativeBaseGame law packet) ≤ 1 - gap at h
  linarith only [h]

/-- A single repetition count works across all actual native laws
and all nonhalting normalized inputs. -/
theorem uniform_native_packed_soundness_9135 (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ (law : NativeLiteralLaw (compiledTiles M input) r hr (compiledMarks M input))
          (packet : NativeOccurrencePacket law) (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]
          (F : FullFidelity (nativeBaseLayout law packet) rows B),
          entangledValue (emittedGame rows B F.fit F.sorted k) ≤ (9135 / 10000 : ℝ) := by
  obtain ⟨gap,hgap,hBase⟩ := uniform_native_nonhalting_base_gap hRank hPeriodic
  obtain ⟨k,hk,hAmp⟩ := uniform_literal_comparison_9135_of_base_gap gap hgap
  refine ⟨k,hk,?_⟩
  intro Γ Λ _ _ _ _ _ _ _ _ M input hn law packet rows B _ F
  apply hAmp rows B F.fit F.sorted
  rw [F.value_eq]
  exact hBase M input hn law packet

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.native_base_value_gap
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_packed_soundness_9135
