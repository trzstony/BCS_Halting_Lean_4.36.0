import ActualBaseSoundness
import ActualRoundRoots
import UniformSeparation

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius
open Filter Topology

namespace HaltingLCS.LiteralTests
open Matrix Turing HaltingLCS.NormalizedTiling
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.LocalWeighted SlofstraSixRows BaseRestrictionGap

noncomputable section
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
  [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

abbrev NonhaltingInput (Γ Λ : Type) [Inhabited Γ] [Inhabited Λ] :=
  {p : TM0.Machine Γ Λ × List Γ // ¬ (TM0.eval p.1 p.2).Dom}

abbrev RawTuple (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
    (mark : Finset (Fin T.length)) {m : ℕ} (N : Finset (Fin m)) :=
  JN T r hr mark → U N

variable (r : ℕ) (hr : 4 < r)

abbrev markedBody (T : Wang.TileSet) (mark : Finset (Fin T.length)) :=
  Σ (m : ℕ) (N : Finset (Fin m)), {u : RawTuple T r hr mark N //
    N.Nonempty ∧ 1 / 2 ≤ hsDistance (markerRoot T r hr mark u) 1}

abbrev NonhaltingWitness (Γ Λ : Type) [Inhabited Γ] [Inhabited Λ]
    [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ] :=
  Σ x : NonhaltingInput Γ Λ,
    markedBody r hr (compiledTiles x.val.1 x.val.2) (compiledMarks x.val.1 x.val.2)

def witnessDefect (w : NonhaltingWitness r hr Γ Λ) : ℝ :=
  jointMean (compiledTiles w.1.val.1 w.1.val.2) r hr
    (compiledMarks w.1.val.1 w.1.val.2) w.2.2.2.val

theorem witnessDefect_nonneg (w : NonhaltingWitness r hr Γ Λ) : 0 ≤ witnessDefect r hr w := by
  unfold witnessDefect jointMean
  exact Finset.sum_nonneg fun x _ => mul_nonneg
    (Rat.cast_nonneg.mpr (presentationWeight_pos _ r hr _ x).le) (CVYBase.hsSq_nonneg _)

theorem uniform_actual_separation_from_no_sequence
    (ω : Filter ℕ) (hω : ω ≤ atTop)
    (h : ¬ ∃ seq : ℕ → NonhaltingWitness r hr Γ Λ,
      Tendsto (witnessDefect r hr ∘ seq) ω (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : TM0.Machine Γ Λ) (input : List Γ),
      ¬ (TM0.eval M input).Dom →
        actualMeanSeparation (compiledTiles M input) r hr (compiledMarks M input) δ := by
  obtain ⟨δ, hδ, hSep⟩ := uniform_separation_of_no_refined_sequence (witnessDefect r hr)
    (witnessDefect_nonneg r hr) ω hω h
  refine ⟨δ, hδ, ?_⟩
  intro M input hn m N hN F hW
  let w : NonhaltingWitness r hr Γ Λ := ⟨⟨(M,input),hn⟩,m,N,⟨F,hN,hW⟩⟩
  have hh := hSep w
  let : Fintype (BaseRelators (compiledTiles M input) r hr (compiledMarks M input)) := Fintype.ofFinite _
  change δ ≤ ∑ a, (presentationWeight (compiledTiles M input) r hr (compiledMarks M input) a : ℝ) *
    CVYBase.hsSq ((value F a.val).val - 1) at hh
  unfold presentationWord
  simp_rw [distance_sq_eq]
  exact hh

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.uniform_actual_separation_from_no_sequence
