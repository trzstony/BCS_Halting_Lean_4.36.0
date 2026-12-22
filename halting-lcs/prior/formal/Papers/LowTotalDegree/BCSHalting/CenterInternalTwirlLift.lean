module
public import Papers.LowTotalDegree.BCSHalting.CenterFiniteTwirlLimit
public import Papers.LowTotalDegree.BCSHalting.CenterExactBoundedLift
import Mathlib.Tactic

/-! A finite twirling formula for the coordinate center expectations
identifies the exact central real lifts. No uniform bound on rank or
on the number of coordinate unitaries is needed. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterInternalTwirlLift
open Filter Matrix Finset TracialMatrixQuotient TracialQuotientAction TracialActionGeometry
open CenterSignRounding CenterWalkSmoothing CenterExactBoundedLift ALTMatrixSmoothing
open TracialCenterSpectralCovariance CenterFiniteTwirlLimit CenterSpectralContraction
open scoped Topology Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (l : Filter ℕ)
variable {J S : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
variable (A : ∀ i, Atoms (J i) (Fin (dim i)))
variable (V : ∀ i, S i → unitary (M dim i))

theorem conjugated_box_lift (U : TracialUnitaryQuotient.Seqs dim)
    (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1)
    (hTwirl : ∀ i, center (A i) (conjMap (U i) (form (A i) (f i))) =
      ((Fintype.card (S i) : ℝ)⁻¹) •
        ∑ j, conjugate (V i j) (conjMap (U i) (form (A i) (f i))))
    (hComm : ∀ j : ∀ i, S i,
      Commute (q dim l (unitaryMatrix dim (fun i => V i (j i))))
        (inner (embedUnits dim l (TracialUnitaryQuotient.q l dim U))
          (q dim l (ofCoefficients dim A f hf)))) :
    ∃ (b : ∀ i, J i → ℝ) (hb : ∀ i j, |b i j| ≤ 1),
      inner (embedUnits dim l (TracialUnitaryQuotient.q l dim U))
        (q dim l (ofCoefficients dim A f hf)) = q dim l (ofCoefficients dim A b hb) := by
  let X : BSeq dim := unitaryMatrix dim U * ofCoefficients dim A f hf * unitaryMatrix dim U⁻¹
  let b (i : ℕ) := coeff (A i) (conjMap (U i) (form (A i) (f i)))
  have hb (i : ℕ) (j : J i) : |b i j| ≤ 1 :=
    abs_coeff_le_of_contract (A i) _ (conj_contracts (A i) (U i) (f i) (hf i)) j
  let Y : BSeq dim := ofCoefficients dim A b hb
  have hX (i : ℕ) : X.val i = conjMap (U i) (form (A i) (f i)) := by
    rw [conjMap_apply]
    have hInv : ((U⁻¹ i).val : M dim i) = (U i).valᴴ := by
      change ((U i)⁻¹).val = _
      rw [← Unitary.star_eq_inv]
      rfl
    calc
      _ = (U i).val * form (A i) (f i) * (U⁻¹ i).val := rfl
      _ = _ := congrArg (fun W : M dim i => (U i).val * form (A i) (f i) * W) hInv
  have hY (i : ℕ) : Y.val i = center (A i) (conjMap (U i) (form (A i) (f i))) := rfl
  refine ⟨b, hb, (exactAction_mk_apply dim l U (ofCoefficients dim A f hf)).trans ?_⟩
  apply twirl_tendsto dim l V X Y
  · intro i
    rw [hX i, hY i]
    exact hTwirl i
  · intro j
    have hact : inner (embedUnits dim l (TracialUnitaryQuotient.q l dim U))
        (q dim l (ofCoefficients dim A f hf)) = q dim l X :=
      exactAction_mk_apply dim l U _
    exact hact ▸ hComm j

theorem conjugated_box_lift_via_internal (U : TracialUnitaryQuotient.Seqs dim)
    (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (Y Z : BSeq dim)
    (hRep : q dim l Y = inner (embedUnits dim l (TracialUnitaryQuotient.q l dim U))
      (q dim l (ofCoefficients dim A f hf)))
    (a : ∀ i, J i → ℝ) (hZ : ∀ i, Z.val i = form (A i) (a i))
    (hTwirl : ∀ i, Z.val i = ((Fintype.card (S i) : ℝ)⁻¹) •
        ∑ j, conjugate (V i j) (Y.val i))
    (hComm : ∀ j : ∀ i, S i,
      Commute (q dim l (unitaryMatrix dim (fun i => V i (j i)))) (q dim l Y)) :
    ∃ (b : ∀ i, J i → ℝ) (hb : ∀ i j, |b i j| ≤ 1),
      inner (embedUnits dim l (TracialUnitaryQuotient.q l dim U))
        (q dim l (ofCoefficients dim A f hf)) = q dim l (ofCoefficients dim A b hb) := by
  let X : BSeq dim := unitaryMatrix dim U * ofCoefficients dim A f hf * unitaryMatrix dim U⁻¹
  have hEq : q dim l X = q dim l Z := by
    rw [← exactAction_mk_apply dim l U (ofCoefficients dim A f hf), ← hRep]
    exact twirl_tendsto dim l V Y Z hTwirl hComm
  have hX (i : ℕ) : X.val i = conjMap (U i) (form (A i) (f i)) := by
    rw [conjMap_apply]
    have hInv : ((U⁻¹ i).val : M dim i) = (U i).valᴴ := by
      change ((U i)⁻¹).val = _
      rw [← Unitary.star_eq_inv]
      rfl
    calc
      _ = (U i).val * form (A i) (f i) * (U⁻¹ i).val := rfl
      _ = _ := congrArg (fun W : M dim i => (U i).val * form (A i) (f i) * W) hInv
  have hn := (q_eq_iff dim l X Z).1 hEq
  apply exact_coefficient_lift dim l A U f hf a
  exact hn.congr' (Eventually.of_forall fun i => by rw [hX i, hZ i])

end Papers.LowTotalDegree.BCSHalting.CenterInternalTwirlLift
