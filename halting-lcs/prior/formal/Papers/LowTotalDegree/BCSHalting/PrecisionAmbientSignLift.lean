module

public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceAction
public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignRounding
public import Papers.LowTotalDegree.BCSHalting.CenterMarkovBoundary
import Mathlib.Tactic

/-! The actual marked unitary becomes a coordinate sign whenever the
separate internal-center theorem supplies a real center representative.
The rounding is exact in the limit and commutes with every center cut. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionAmbientSignLift

open Turing Filter Matrix MatrixMachineWitness PrecisionCountersequence
open PrecisionCountersequenceAction
open CenterSignRounding CenterMarkovBoundary TracialMatrixQuotient TracialQuotientAction
open HaltingGroupWitness (value)
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

abbrev dims (a : ℕ → Counterexample n h M₀) := fun i => (a i).dim

def readMark : TracialUnitaryQuotient.Seqs (dims a) :=
  fun i => value (a i).unitary (markedWord (n + 1))

theorem readMark_matrix (hk : Tendsto (fun i => (a i).k) l atTop) :
    (matrixRepresentation l a hk (wordElement (n + 1) (markedWord (n + 1)))).val =
      q (dims a) l (unitaryMatrix (dims a) (readMark a)) := by
  unfold matrixRepresentation
  rw [MonoidHom.comp_apply, representation_word, wordImage, embedUnits_mk]
  rfl

theorem lift_marked_sign (hk : Tendsto (fun i => (a i).k) l atTop)
    (A : ∀ i, Atoms (J i) (Fin (dims a i))) (Y : BSeq (dims a)) (f : ∀ i, J i → ℝ)
    (hY : ∀ i, Y.val i = form (A i) (f i))
    (he : q (dims a) l Y =
      (matrixRepresentation l a hk (wordElement (n + 1) (markedWord (n + 1)))).val) :
    ∃ Z : TracialUnitaryQuotient.Seqs (dims a),
      TracialUnitaryQuotient.q l (dims a) Z = TracialUnitaryQuotient.q l (dims a) (readMark a) ∧
      ∀ i (s : J i → Bool),
        Commute (Z i : TracialMatrixQuotient.M (dims a) i) (cutProj (A i) s) := by
  let Z := TracialCenterSignRounding.roundedUnits (dims a) A (readMark a)
  have hr := TracialCenterSignRounding.rounded_eq_of_center_representative (dims a) l A (readMark a)
    Y f hY ((readMark_matrix a l hk).symm.trans he.symm)
  refine ⟨Z, (q_unitaryMatrix_eq_iff (dims a) l _ _).1 hr.symm, ?_⟩
  intro i s
  change rounded (A i) (readMark a i).val * cutProj (A i) s =
    cutProj (A i) s * rounded (A i) (readMark a i).val
  simp only [rounded, cutProj, form_mul]
  congr 1
  funext j
  exact mul_comm _ _

end Papers.LowTotalDegree.BCSHalting.PrecisionAmbientSignLift
