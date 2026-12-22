import NormalizedTiling
import HaltingLCSLocalUniform
import Papers.LowTotalDegree.BCSHalting.HaltingLCSRootWords
import Mathlib.Tactic

/-! Compose actual arbitrary-input machine halting, the finite algebra
witness, all literal five-family words, and the disjoint LCS compiler.
A finite registry takes care of public and private generator names:
several names may evaluate to the same matrix unit, but the LCS
compiler and sampling retain their distinct occurrences. -/

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.Positive

open Turing Matrix
open HaltingLCS.NormalizedTiling HaltingLCS.DesignatedCorner
open HaltingLCS.LocalWeighted QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingGroupWitness

noncomputable section

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
  [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

abbrev Coeff (M : TM0.Machine Γ Λ) (input : List Γ) :=
  FreeAlgebra (ZMod 2) (TilingGenerator (compiledTiles M input).length)

def relationCoefficients (M : TM0.Machine Γ Λ) (input : List Γ) : Set (Coeff M input) :=
  {a | ∃ p ∈ tilingRelators (compiledTiles M input), p.polynomial = a}

def markCoeff (M : TM0.Machine Γ Λ) (input : List Γ) : Coeff M input :=
  (markExpression (compiledMarks M input)).polynomial

def renameWord {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  w.map fun a => (f a.1, a.2)

theorem value_rename {X Y G : Type} [Group G] (f : X → Y) (g : Y → G) (w : Word X) :
    value g (renameWord f w) = value (g ∘ f) w := by
  simp only [renameWord, value, HaltingConjugacyWords.eval, List.map_map]
  rfl

theorem halting_uniform_solution (M : TM0.Machine Γ Λ) (input : List Γ)
    (halts : (TM0.eval M input).Dom) {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype R]
    (rels : R → Word I) (W : Word I) (ν : R → ℚ)
    {r : ℕ} (hr : 4 < r)
    (names : I → Name r hr (Coeff M input))
    (hTested : ∀ k, Tested (↑(Submodule.span (ZMod 2) (relationCoefficients M input)))
      (renameWord names (rels k)))
    (i j : Index r) (hij : Allowed r hr i j)
    (hW : renameWord names W = relWord i j hij (markCoeff M input)) :
    ∃ n, 0 < n ∧ Nonempty (BaseGame.OperatorSolution (uniformLayout rels W ν) n) := by
  obtain ⟨B, hRing, hAlg, hFinite, φ, hMarker, hKill⟩ :=
    (halts_iff_finite_marked_model M input).1 halts
  let _ : Ring B := hRing
  let _ : Algebra (ZMod 2) B := hAlg
  let _ : Finite B := hFinite
  have hRel (a : Coeff M input) (ha : a ∈
      Submodule.span (ZMod 2) (relationCoefficients M input)) : φ a = 0 :=
    span_killed φ _ (by
      rintro _ ⟨p, hp, rfl⟩
      exact hKill p hp) a ha
  obtain ⟨G, hGroup, hGFinite, f, hf, hMarkerF⟩ :=
    finite_root_model φ.toRingHom _ hRel i j hij (markCoeff M input) hMarker
  let _ : Group G := hGroup
  let _ : Finite G := hGFinite
  apply quotient_uniform_operator_solution rels W ν (f ∘ names)
  · intro k
    rw [← value_rename]
    exact hf _ (hTested k)
  · rw [← value_rename, hW]
    exact hMarkerF

end

end HaltingLCS.Positive
