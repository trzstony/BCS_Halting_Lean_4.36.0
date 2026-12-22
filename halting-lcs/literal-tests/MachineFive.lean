import CanonicalFiveFamilies
import WeightedSupport
import NormalizedTiling

set_option autoImplicit false

namespace HaltingLCS.LiteralTests

open Turing
open HaltingLCS.NormalizedTiling HaltingLCS.DetectingSupport
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSRootWords
open HaltingGroupWitness (Word value)
open scoped BigOperators

noncomputable section

variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)

abbrev ActualSeed := Σ f : Family,
  Seeds r hr (relLaw T).Seed (firstLaw T).Seed ((firstLaw T).Seed × (firstLaw T).Seed) f

abbrev Names := HaltingLCSRootWords.Name r hr (BinaryAlgebra (TilingGenerator T.length))

def wordFor (a : ActualSeed T r hr) : Word (Names T r hr) := actualWords T r hr a.1 a.2

def massOnWords (w : Set.range (wordFor T r hr)) : ℚ :=
  supportedWeight (wordFor T r hr) (seedWeight r hr _ _ _) w

theorem massOnWords_pos (w : Set.range (wordFor T r hr)) : 0 < massOnWords T r hr w :=
  supportedWeight_pos _ _ (seedWeight_pos r hr _ _ _) w

local instance wordRangeFintype : Fintype (Set.range (wordFor T r hr)) := Fintype.ofFinite _

theorem massOnWords_total :
    ∑ w : Set.range (wordFor T r hr), massOnWords T r hr w = 1 :=
  supportedWeight_sum _ _ (seedWeight_normalized r hr _ _ _)

def markerWord (mark : Finset (Fin T.length)) : Word (Names T r hr) :=
  relWord (i0 r hr) (.inr (.inr ())) (by
    refine ⟨by simp [i0], ?_⟩
    change 0 ≤ 2
    decide) (literalMarker mark).val

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
  [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- A finitely represented halting computation satisfies every word
with positive sampling weight in all five actual Section 4 families,
with the specified marker surviving. -/
theorem halts_finite_five_model (M : TM0.Machine Γ Λ) (input : List Γ)
    (halts : (TM0.eval M input).Dom) :
    let T := compiledTiles M input
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : Names T r hr → G),
      (∀ a : ActualSeed T r hr, value f (wordFor T r hr a) = 1) ∧
        value f (markerWord T r hr (compiledMarks M input)) ≠ 1 := by
  dsimp only
  let T := compiledTiles M input
  obtain ⟨B, hB, hA, hF, φ, hW, hR⟩ := (halts_iff_finite_marked_model M input).1 halts
  let _ : Ring B := hB
  let _ : Algebra (ZMod 2) B := hA
  let _ : Finite B := hF
  let ψ := φ.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toAlgHom
  have hψ (a : BinaryAlgebra (TilingGenerator T.length)) (ha : a ∈ relationSet T) : ψ a = 0 := by
    obtain ⟨s, rfl⟩ := ha
    exact kills_literal_span T φ hR s.val s.property
  have hmark : ψ (literalMarker (compiledMarks M input)).val ≠ 0 := by
    change φ (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
      ((literalMarker (compiledMarks M input)).val)) ≠ 0
    rw [literal_marker_value]
    exact hW
  have hij : Allowed r hr (i0 r hr) (.inr (.inr ())) := by
    refine ⟨by simp [i0], ?_⟩
    change 0 ≤ 2
    decide
  obtain ⟨G, hG, hGF, f, hf, hw⟩ := finite_root_model ψ.toRingHom (relationSet T) hψ
    (i0 r hr) (.inr (.inr ())) hij (literalMarker (compiledMarks M input)).val hmark
  let _ : Group G := hG
  let _ : Finite G := hGF
  exact ⟨G, hG, hGF, f, fun a => hf _ (actualWords_tested T r hr a.1 a.2), hw⟩

end

end HaltingLCS.LiteralTests
