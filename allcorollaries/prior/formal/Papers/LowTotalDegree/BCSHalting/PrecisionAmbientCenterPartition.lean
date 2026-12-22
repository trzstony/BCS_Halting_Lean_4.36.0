module
public import Papers.LowTotalDegree.BCSHalting.PrecisionAmbientCenter
public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceLivePartition
public import Papers.LowTotalDegree.BCSHalting.CenterInternalTwirlLift
import Mathlib.Tactic

/-! The literal verifier P letters, including their inverse words,
act on the finite real center model whenever finite internal twirling
identifies the center of the H commutant. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionAmbientCenterPartition
open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration MatrixGroupWords
open MatrixRationalSOSSearch MatrixSOSKazhdanInputs
open PrecisionCountersequence PrecisionCountersequenceAction
open PrecisionCountersequenceGaps PrecisionAmbientCenter CenterTracialPartition CenterSignRounding
open TracialMatrixQuotient TracialQuotientAction TracialCenterSpectralCovariance
open TracialActionGeometry TracialQuotientStar
open CenterInternalTwirlLift CenterWalkSmoothing ALTMatrixSmoothing CenterSpectralContraction
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable (hk : Tendsto (fun i => (a i).k) l atTop)

def pGen (g : PLetter (n + 1)) (b : Bool) : PGroup (n + 1) :=
  denote (n + 1) (pLabel (n + 1)) [(g, b)]

theorem pGen_exact (g : PLetter (n + 1)) (b : Bool) :
    matrixRepresentation l a hk (pIncl (n + 1) (pGen g b)) =
      embedUnits (dimensions a) l (TracialUnitaryQuotient.q l (dimensions a)
        (chosenGen (dimensions a) (family a (pLabel (n + 1))) g b)) := by
  unfold matrixRepresentation
  rw [MonoidHom.comp_apply]
  have hw : pIncl (n + 1) (pGen g b) = wordElement (n + 1) [(pLabel (n + 1) g, b)] := by
    apply Subtype.ext
    cases b <;> rfl
  rw [hw, representation_word]
  congr 1
  unfold wordImage
  congr 1
  funext i
  cases b <;> simp [chosenGen, family, HaltingGroupWitness.value, Unitary.star_eq_inv]

variable {J S : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
variable (A : ∀ i, Atoms (J i) (Fin ((a i).dim)))
variable (V : ∀ i, S i → unitary (M (dimensions a) i))

set_option synthInstance.maxHeartbeats 240000 in
-- Resolve the commutant subtype instances over the original quotient.
set_option maxHeartbeats 1000000 in
-- Keep the exact generator embedding and the coordinate representatives explicit.
theorem invariant_of_internal_twirl
    (hBoxes : ∀ (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1),
      let φ := matrixRepresentation l a hk
      ∃ (hc : q (dimensions a) l (ofCoefficients (dimensions a) A f hf) ∈ hCommutant φ),
        (⟨_, hc⟩ : hCommutant φ) ∈ Subring.center (hCommutant φ))
    (hUnits : ∀ j : ∀ i, S i, q (dimensions a) l
      (unitaryMatrix (dimensions a) (fun i => V i (j i))) ∈
        hCommutant (matrixRepresentation l a hk))
    (hTwirl : ∀ X ∈ hCommutant (matrixRepresentation l a hk), star X = X →
      ∃ (Y Z : BSeq (dimensions a)) (b : ∀ i, J i → ℝ),
        q (dimensions a) l Y = X ∧ (∀ i, Z.val i = form (A i) (b i)) ∧
        ∀ i, Z.val i = ((Fintype.card (S i) : ℝ)⁻¹) •
          ∑ j, conjugate (V i j) (Y.val i)) :
    ExactCenterInvariant (dimensions a) A (family a (pLabel (n + 1))) l := by
  intro g b f hf
  obtain ⟨hF, hZ⟩ := hBoxes f hf
  let φ := matrixRepresentation l a hk
  let z : hCommutant φ := ⟨_, hF⟩
  let z' := commutantConjugation φ (pGen g b) z
  have hcent := p_conj_normalizes_center φ (pGen g b) (x := z) hZ
  have hact : z'.val = inner (embedUnits (dimensions a) l
      (TracialUnitaryQuotient.q l (dimensions a) (chosenGen (dimensions a)
        (family a (pLabel (n + 1))) g b)))
        (q (dimensions a) l (ofCoefficients (dimensions a) A f hf)) := by
    change inner (φ (pIncl _ (pGen g b))) _ = _
    rw [pGen_exact a l hk]
  let U₀ := chosenGen (dimensions a) (family a (pLabel (n + 1))) g b
  let u := embedUnits (dimensions a) l (TracialUnitaryQuotient.q l (dimensions a) U₀)
  let F : BSeq (dimensions a) := ofCoefficients (dimensions a) A f hf
  have hF₀ : star F = F := by
    apply Subtype.ext
    funext i
    exact (form_hermitian (A i) (f i)).eq
  have hu : star u.val = u.inv := embedUnits_star (dimensions a) l _
  have hui : star u.inv = u.val := by rw [← hu, star_star]
  have hStar : star z'.val = z'.val := by
    rw [hact]
    change star (u.val * q (dimensions a) l F * u.inv) =
      u.val * q (dimensions a) l F * u.inv
    rw [star_mul, star_mul, hui, hu, star_q, hF₀, mul_assoc]
  obtain ⟨Y, Z, aa, hRep, hForm, hAvg⟩ := hTwirl z'.val z'.property hStar
  refine conjugated_box_lift_via_internal (dimensions a) l A V _ f hf Y Z
    (hRep.trans hact) aa hForm hAvg ?_
  intro j
  let v : hCommutant φ := ⟨_, hUnits j⟩
  have hv := congrArg Subtype.val (Subring.mem_center_iff.mp hcent v)
  rw [hRep]
  exact hv

end Papers.LowTotalDegree.BCSHalting.PrecisionAmbientCenterPartition
