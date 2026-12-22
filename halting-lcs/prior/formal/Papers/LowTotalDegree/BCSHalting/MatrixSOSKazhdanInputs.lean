module

public import Papers.LowTotalDegree.BCSHalting.MatrixSOSCompilerComputable
public import Papers.LowTotalDegree.BCSHalting.KazhdanDisplacement
import Mathlib.Tactic

/-! The actual fixed matrix alphabets for effective certificates and the
precise implication from the projected Kazhdan estimate. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixSOSKazhdanInputs

open MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch
open MatrixRationalSOSCandidate
open HaltingGroupWitness (Word)
open scoped BigOperators

def pLabel (n : ℕ) : PLetter n → Letter n := .inl
def hLabel (n : ℕ) : HLetter n → Letter n := .inr

theorem p_group (n : ℕ) : group n (pLabel n) = pGenerated n := rfl
theorem h_group (n : ℕ) : group n (hLabel n) = hGenerated n := rfl

/-- The P₁ alphabet excludes transvections into the first column. -/
abbrev POneLetter (n : ℕ) := {s : PLetter n // s.1.val.2 ≠ 0}

def pOneLabel (n : ℕ) (s : POneLetter n) : Letter n := pLabel n s.val

instance (r : ℕ) : Primcodable (OffDiagonal r) :=
  Primcodable.subtype ((Primrec.eq.comp Primrec.fst Primrec.snd).not)

instance (n : ℕ) : Primcodable (POneLetter n) :=
  Primcodable.subtype <| PrimrecPred.not <|
    ((Primrec.eq.comp (Primrec.dom_finite fun s : PLetter n => s.1.val.2) (Primrec.const 0)))

theorem displacement_of_projected {I : Type} (n : ℕ) (label : I → Letter n)
    (S : List (Word I)) (w : Word I) (C : PrimitiveGaussianCodes.RatCode) (κ : ℝ)
    (hκ : 0 < κ) (hC : 4 / κ ^ 2 ≤ (PrimitiveGaussianCodes.ratValue C : ℝ))
    (hProjected : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∀ (π : group n label →* (H ≃ₗᵢ[ℂ] H)) (ξ : H),
      ∃ ξfix : H, (∀ g, π g ξfix = ξfix) ∧ ∃ j : Fin S.length,
        κ * ‖ξ - ξfix‖ ≤ ‖π (denote n label (S.get j)) (ξ - ξfix) - (ξ - ξfix)‖) :
    DisplacementBound n label S w C := by
  intro H _ _ _ π ξ
  obtain ⟨ξfix, hfix, hLower⟩ := hProjected H π ξ
  let s := fun j : Fin S.length => denote n label (S.get j)
  let E := ∑ j, ‖π (s j) ξ - ξ‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hUpper (j : Fin S.length) : ‖π (s j) ξ - ξ‖ ≤ Real.sqrt E := by
    apply (Real.le_sqrt (norm_nonneg _) hE).mpr
    exact Finset.single_le_sum (fun i _ => sq_nonneg ‖π (s i) ξ - ξ‖) (Finset.mem_univ j)
  have hd := KazhdanDisplacement.displacement_bound (fun g => π g) s ξ ξfix hfix
    κ (Real.sqrt E) hκ hLower hUpper (denote n label w)
  calc
    ‖π (denote n label w) ξ - ξ‖ ^ 2 ≤ (2 * Real.sqrt E / κ) ^ 2 := by gcongr
    _ = (4 / κ ^ 2) * E := by rw [div_pow, mul_pow, Real.sq_sqrt hE]; ring
    _ ≤ (PrimitiveGaussianCodes.ratValue C : ℝ) * E := mul_le_mul_of_nonneg_right hC hE

end Papers.LowTotalDegree.BCSHalting.MatrixSOSKazhdanInputs
