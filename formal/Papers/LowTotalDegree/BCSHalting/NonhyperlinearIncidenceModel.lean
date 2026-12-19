module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearIncidence
public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearRowModel
public import Papers.LowTotalDegree.BCSHalting.BaseStrategyApproximation
import Mathlib.Tactic

/-! A consistent family of actual ternary incidence witnesses separates
the central involution by a finite-dimensional representation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearIncidenceModel

open QuantumParallelRepetition ThreeVariableVerifierCore VerifierPerfectIncidence
open NonhyperlinearIncidence NonhyperlinearRowModel NonhyperlinearWireGroup
open NumericWireCode VerifierWireFormat
open BaseSpectral (sign)
open scoped ComplexOrder MatrixOrder
open BaseStrategyApproximation (asUnitary)
open BaseRestrictionGap (U)
open Matrix

variable {m : ℕ}

def equation (r : RowCode) : Equation ℕ :=
  ((realize r).atSlot, (realize r).rhs)

theorem reflection_hermitian (Q : POVM Bool (Fin m)) : (reflection Q).IsHermitian := by
  rw [reflection, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    (Q.positive false).isHermitian.eq, (Q.positive true).isHermitian.eq]

def operator (Q : ℕ → POVM Bool (Fin m)) (v : ℕ) : U (Fin m) :=
  if h : reflection (Q v) * reflection (Q v) = 1 then
    asUnitary (reflection (Q v)) (reflection_hermitian (Q v)) h else 1

theorem operator_coe (Q : ℕ → POVM Bool (Fin m)) (v : ℕ)
    (h : reflection (Q v) * reflection (Q v) = 1) :
    (operator Q v : M m) = reflection (Q v) := by
  rw [operator, dite_eq_left h]; rfl

def assignment (Q : ℕ → POVM Bool (Fin m)) : Letter → U (Fin m)
  | none => -1
  | some v => operator Q v

private theorem row_coe (Q : ℕ → POVM Bool (Fin m)) (r : RowCode)
    (h : HasRow Q (equation r)) (i : Fin 3) :
    (assignment Q (some ((equation r).1 i)) : M m) =
      reflection (Q ((equation r).1 i)) :=
  operator_coe Q _ ((incidence_row Q (equation r) h).1 i)

private theorem row_square (Q : ℕ → POVM Bool (Fin m)) (r : RowCode)
    (h : HasRow Q (equation r)) (i : Fin 3) :
    assignment Q (some ((equation r).1 i)) * assignment Q (some ((equation r).1 i)) = 1 := by
  apply Subtype.ext
  change (assignment Q _ : M m) * (assignment Q _ : M m) = 1
  rw [row_coe Q r h i]
  exact (incidence_row Q (equation r) h).1 i

private theorem row_commute (Q : ℕ → POVM Bool (Fin m)) (r : RowCode)
    (h : HasRow Q (equation r)) (i j : Fin 3) :
    Commute (assignment Q (some ((equation r).1 i))) (assignment Q (some ((equation r).1 j))) := by
  apply Subtype.ext
  change (assignment Q _ : M m) * (assignment Q _ : M m) =
    (assignment Q _ : M m) * (assignment Q _ : M m)
  rw [row_coe Q r h i, row_coe Q r h j]
  exact ((incidence_row Q (equation r) h).2.1 i j).eq

theorem model_of_incidence (Q : ℕ → POVM Bool (Fin m)) (L : List RowCode) (hm : 0 < m)
    (h : ∀ r ∈ L, HasRow Q (equation r)) :
    Model L (assignment Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (-1 : U (Fin m)) * (-1) = 1
    simp
  · intro hJ
    let i : Fin m := ⟨0, hm⟩
    have he := congrArg (fun A : U (Fin m) => (A : M m) i i) hJ
    norm_num [assignment, Unitary.coe_neg, Matrix.one_apply] at he
  · intro r hr v hv
    simp only [rowVars, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact row_square Q r (h r hr) 0
    · exact row_square Q r (h r hr) 1
    · exact row_square Q r (h r hr) 2
  · intro r hr v hv
    change (-1 : U (Fin m)) * assignment Q v = assignment Q v * (-1)
    simp
  · exact fun r hr => row_commute Q r (h r hr) 0 1
  · exact fun r hr => row_commute Q r (h r hr) 0 2
  · exact fun r hr => row_commute Q r (h r hr) 1 2
  · intro r hr
    apply Subtype.ext
    have hp := (incidence_row Q (equation r) (h r hr)).2.2
    have h₀ := row_coe Q r (h r hr) 0
    have h₁ := row_coe Q r (h r hr) 1
    have h₂ := row_coe Q r (h r hr) 2
    change (assignment Q (some r.1) : M m) * ((assignment Q (some r.2.1) : M m) *
      (assignment Q (some r.2.2.1) : M m)) = _
    change (assignment Q (some r.1) : M m) = reflection (Q r.1) at h₀
    change (assignment Q (some r.2.1) : M m) = reflection (Q r.2.1) at h₁
    change (assignment Q (some r.2.2.1) : M m) = reflection (Q r.2.2.1) at h₂
    rw [h₀, h₁, h₂]
    change reflection (Q r.1) * (reflection (Q r.2.1) * reflection (Q r.2.2.1)) =
      sign r.2.2.2.1 • 1 at hp
    rw [hp]
    cases r.2.2.2.1 <;> simp [sign, assignment, Unitary.coe_neg]

theorem mark_survives_of_incidence (Q : ℕ → POVM Bool (Fin m)) (L : List RowCode) (hm : 0 < m)
    (h : ∀ r ∈ L, HasRow Q (equation r)) : marked L ≠ 1 :=
  mark_survives L (assignment Q) (model_of_incidence Q L hm h)

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearIncidenceModel
