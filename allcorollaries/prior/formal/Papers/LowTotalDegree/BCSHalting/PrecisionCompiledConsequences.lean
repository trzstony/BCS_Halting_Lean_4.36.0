module

public import Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCompiler
import Mathlib.Tactic

/-! Every per-word commutator estimate follows from passing the single
compiled list at its common minimum tolerance. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCompiledConsequences

open MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch MatrixSOSKazhdanInputs
open MatrixRationalSOSCandidate PrecisionCanonicalWords PrecisionFiniteCompiler
open PrecisionTransvectionLists MatrixSOSEffectiveCertificate SlofstraSixRows
open HaltingGroupWitness (Word value value_cons value_nil)
open PrimitiveGaussianCodes (RatCode ratValue ratValue_ofRat)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder BigOperators

variable {m : Type} [Fintype m] [DecidableEq m]

theorem value_relabel_tuple {I Q : Type} [Group Q] {n : ℕ} (label : I → Letter n)
    (U : Letter n → Q) (w : Word I) :
    value U (relabel label w) = value (fun i => U (label i)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    simpa only [relabel, List.map_cons, value_cons] using
      congrArg ((if b then (U (label i))⁻¹ else U (label i)) * ·) ih

def Passes {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n)
    (U : Letter (n + 1) → unitary (Matrix m m ℂ)) : Prop :=
  ∀ r ∈ (output hk s h).1, hsDistance (value U r) 1 ≤ ((output hk s h).2 : ℝ)

private theorem oneRun_bound {n k : ℕ} {I : Type} [Encodable I] (hk : 0 < k)
    (s : Setup n) (h : Bounds n) (label : I → Letter (n + 1)) (S : List (Word I)) (w : Word I)
    (C : RatCode) (hbound : DisplacementBound (n + 1) label S w C)
    (U : Letter (n + 1) → unitary (Matrix m m ℂ)) (hU : Passes hk s h U)
    (X : Matrix m m ℂ) (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (hmem : let R := compile (n + 1) label S w C (betaCode k s) (betaCode_pos hk s) hbound
      (R.1.map (relabel label), ratValue R.2) ∈ certificateRuns hk s h) :
    commutatorNorm (value U (relabel label w)) X ^ 2 ≤
      (ratValue C : ℝ) * (∑ j : Fin S.length,
        commutatorNorm (value U (relabel label (S.get j))) X ^ 2) +
        (ratValue (betaCode k s) : ℝ) := by
  simp_rw [value_relabel_tuple label U]
  apply compile_bound (n + 1) label S w C (betaCode k s) (betaCode_pos hk s) hbound
    (fun i => U (label i)) X hl hr
  let R := compile (n + 1) label S w C (betaCode k s) (betaCode_pos hk s) hbound
  intro u hu
  have h₀ : relabel label u ∈ (output hk s h).1 :=
    List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(R.1.map (relabel label), ratValue R.2), hmem, List.mem_map.mpr ⟨u, hu, rfl⟩⟩)
  have hd := output_le_run hk s h _ hmem
  rw [← value_relabel_tuple label U]
  exact (hU _ h₀).trans (by exact_mod_cast hd)

theorem p_bound {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n)
    (U : Letter (n + 1) → unitary (Matrix m m ℂ)) (hU : Passes hk s h U)
    (X : Matrix m m ℂ) (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (w : Word (PLetter (n + 1))) (hw : w ∈ s.top) :
    commutatorNorm (value U (relabel (pLabel (n + 1)) w)) X ^ 2 ≤
      (ratValue h.Cₚ : ℝ) * (∑ j : Fin (generators (n + 1)).length,
        commutatorNorm (value U (relabel (pLabel (n + 1)) ((generators (n + 1)).get j))) X ^ 2) +
        (PrecisionListBudget.slack k (count s) : ℝ) := by
  rw [← ratValue_ofRat (PrecisionListBudget.slack k (count s))]
  apply oneRun_bound hk s h (pLabel (n + 1)) (generators (n + 1)) w h.Cₚ (h.p w) U hU X hl hr
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))

theorem pOne_bound {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n)
    (U : Letter (n + 1) → unitary (Matrix m m ℂ)) (hU : Passes hk s h U)
    (X : Matrix m m ℂ) (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (w : Word (POneLetter (n + 1))) (hw : w ∈ s.pOne) :
    commutatorNorm (value U (relabel (pOneLabel (n + 1)) w)) X ^ 2 ≤
      (ratValue h.Cₚ₁ : ℝ) * (∑ j : Fin (pOneGenerators (n + 1)).length,
        commutatorNorm
          (value U (relabel (pOneLabel (n + 1)) ((pOneGenerators (n + 1)).get j))) X ^ 2) +
        (PrecisionListBudget.slack k (count s) : ℝ) := by
  rw [← ratValue_ofRat (PrecisionListBudget.slack k (count s))]
  apply oneRun_bound hk s h (pOneLabel (n + 1)) (pOneGenerators (n + 1)) w h.Cₚ₁
    (h.pOne w) U hU X hl hr
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩))

theorem h_bound {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n)
    (U : Letter (n + 1) → unitary (Matrix m m ℂ)) (hU : Passes hk s h U)
    (X : Matrix m m ℂ) (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (w : Word (HLetter (n + 1))) (hw : w ∈ s.h) :
    commutatorNorm (value U (relabel (hLabel (n + 1)) w)) X ^ 2 ≤
      (ratValue h.Cₕ : ℝ) * (∑ j : Fin (hGenerators (n + 1)).length,
        commutatorNorm (value U (relabel (hLabel (n + 1)) ((hGenerators (n + 1)).get j))) X ^ 2) +
        (PrecisionListBudget.slack k (count s) : ℝ) := by
  rw [← ratValue_ofRat (PrecisionListBudget.slack k (count s))]
  apply oneRun_bound hk s h (hLabel (n + 1)) (hGenerators (n + 1)) w h.Cₕ (h.h w) U hU X hl hr
  exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)

end Papers.LowTotalDegree.BCSHalting.PrecisionCompiledConsequences
