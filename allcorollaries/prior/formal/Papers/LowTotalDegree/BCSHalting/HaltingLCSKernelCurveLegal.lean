module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveCorrection
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-! Literal linear answer spaces of the two punctured curve branches.
The link test has two disjoint copies of the proof slot type; every
input-half position draws the same input bit. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveCorrection

open Polynomial ProjectionPCPCurves
open CVY
open scoped BigOperators

variable {F B : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra Bit F] {p : ℕ}

def evaluations (nodes : Fin p → F) : F[X] →ₗ[Bit] (Fin p → F) :=
  LinearMap.pi fun a => (Polynomial.leval (nodes a)).restrictScalars Bit

def bounded (d : ℕ) : Submodule Bit F[X] :=
  (Polynomial.degreeLE F d).restrictScalars Bit

omit [Fintype F] [DecidableEq F] in
theorem mem_bounded {d : ℕ} {P : F[X]} : P ∈ bounded (F := F) d ↔ P.natDegree ≤ d := by
  change P ∈ Polynomial.degreeLE F d ↔ _
  rw [Polynomial.mem_degreeLE, Polynomial.natDegree_le_iff_degree_le]

/-- Encoded field evaluation for each distinct punctured-parameter slot. -/
def proofWordLinear (nodes : Fin p → F) (enc : B → F →ₗ[Bit] Bit) :
    F[X] →ₗ[Bit] (Slot (B := B) nodes → Bit) :=
  LinearMap.pi fun s =>
    (enc s.2).comp ((Polynomial.leval s.1.val).restrictScalars Bit)

def legalCurve (nodes : Fin p → F) (enc : B → F →ₗ[Bit] Bit) (d : ℕ)
    (C : Submodule Bit (Fin p → F)) : Submodule Bit (Slot (B := B) nodes → Bit) :=
  ((bounded d) ⊓ C.comap (evaluations nodes)).map (proofWordLinear nodes enc)

theorem legalCurve_iff (nodes : Fin p → F) (enc : B → F →ₗ[Bit] Bit) (d : ℕ)
    (C : Submodule Bit (Fin p → F)) (word : Slot (B := B) nodes → Bit) :
    word ∈ legalCurve nodes enc d C ↔
      ∃ P : F[X], P.natDegree ≤ d ∧ (fun a => P.eval (nodes a)) ∈ C ∧
        (fun s : Slot (B := B) nodes => enc s.2 (P.eval s.1.val)) = word := by
  simp only [legalCurve, Submodule.mem_map, Submodule.mem_inf, mem_bounded, Submodule.mem_comap,
    and_assoc]
  rfl

def linkWord (nodes : Fin p → F) (enc : B → F →ₗ[Bit] Bit)
    (lambda : F →ₗ[Bit] Bit) (t : F) :
    F[X] →ₗ[Bit] (Slot (B := B) nodes ⊕ Slot (B := B) nodes → Bit) :=
  LinearMap.pi fun s =>
    match s with
    | .inl a => (enc a.2).comp ((Polynomial.leval a.1.val).restrictScalars Bit)
    | .inr _ => lambda.comp ((Polynomial.leval t).restrictScalars Bit)

def legalLink (nodes : Fin p → F) (enc : B → F →ₗ[Bit] Bit)
    (lambda : F →ₗ[Bit] Bit) (t : F) (d : ℕ) :
    Submodule Bit (Slot (B := B) nodes ⊕ Slot (B := B) nodes → Bit) :=
  (bounded d).map (linkWord nodes enc lambda t)

theorem legalLink_iff (nodes : Fin p → F) (enc : B → F →ₗ[Bit] Bit)
    (lambda : F →ₗ[Bit] Bit) (t : F) (d : ℕ)
    (word : Slot (B := B) nodes ⊕ Slot (B := B) nodes → Bit) :
    word ∈ legalLink nodes enc lambda t d ↔
      ∃ P : F[X], P.natDegree ≤ d ∧
        Sum.elim (fun s : Slot (B := B) nodes => enc s.2 (P.eval s.1.val))
          (fun _ : Slot (B := B) nodes => lambda (P.eval t)) = word := by
  simp only [legalLink, Submodule.mem_map, mem_bounded]
  have h (P : F[X]) : linkWord nodes enc lambda t P =
      Sum.elim (fun s : Slot (B := B) nodes => enc s.2 (P.eval s.1.val))
        (fun _ : Slot (B := B) nodes => lambda (P.eval t)) := by
    funext s
    cases s <;> rfl
  simp only [h]

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveCorrection
