module

public import Papers.LowTotalDegree.BCSHalting.CenterRankClassSignLift
public import Papers.LowTotalDegree.BCSHalting.PrecisionAmbientSignLift
public import Papers.LowTotalDegree.BCSHalting.PrecisionAmbientCenter
import Mathlib.Tactic

/-! Lift the actual central-column words to finite signs of the
ambient rank-class algebra. This includes both z_j(1) and z_j(w). -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionRankClassSigns
open Turing Filter Matrix MatrixMachineWitness
open PrecisionCountersequence PrecisionCountersequenceAction PrecisionCountersequenceGaps
open PrecisionAmbientCenter PrecisionAmbientSignLift CenterRankClassInternal CenterRankClassSignLift
open TracialMatrixQuotient TracialQuotientAction TracialActionGeometry CenterMarkovBoundary
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable (hk : Tendsto (fun i => (a i).k) l atTop)

theorem centralColumn_square (j : Fin (n + 1 + 3)) (b : MatrixMachineWitness.A) :
    let w := hIncl (n + 1) (hCentral (n + 1) j b)
    w * w = 1 := by
  apply Subtype.ext
  exact cEntry_sq (n + 1) j b

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (s r : ∀ i, J i → ℕ) [∀ i j, NeZero (s i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (s i j) × Fin (r i j))
  (Σ j : J i, Fin (s i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin ((a i).dim)) (Fin ((a i).dim)) ℂ)

set_option synthInstance.maxHeartbeats 240000 in
-- Elaborate the actual center subtype of the tracial quotient.
set_option maxHeartbeats 1000000 in
-- Compare the matrix and unitary tracial quotients on finite signs.
theorem exists_column_sign
    (hInt : HasInternalRankModel (dimensions a) s r T l
      (hCommutant (matrixRepresentation l a hk)))
    (j : Fin (n + 1 + 3)) (b : MatrixMachineWitness.A) :
    ∃ Z : TracialUnitaryQuotient.Seqs (dimensions a),
      TracialUnitaryQuotient.q l (dimensions a) Z =
        representation l a hk (hIncl (n + 1) (hCentral (n + 1) j b)) ∧
      (∀ i, (Z i).val.IsHermitian) ∧
      (∀ i (c : J i → Bool), Commute (Z i).val
        (cutProj (CenterRankClassInternal.A (dimensions a) s r T i) c)) ∧
      ∃ f : ∀ i, J i → ℝ, Z = TracialCenterSignRounding.signUnits (dimensions a)
        (CenterRankClassInternal.A (dimensions a) s r T) f := by
  let φ := matrixRepresentation l a hk
  let w := hIncl (n + 1) (hCentral (n + 1) j b)
  let x := (φ w).val
  have hw : w * w = 1 := centralColumn_square j b
  have hu : φ w * φ w = 1 := by rw [← map_mul, hw, map_one]
  have hi : (φ w)⁻¹ = φ w := (eq_inv_of_mul_eq_one_right hu).symm
  have hxSq : x * x = 1 := congrArg Units.val hu
  have hxStar : star x = x := by
    change star (φ w).val = (φ w).val
    have he : star (φ w).val = (φ w).inv :=
      embedUnits_star (dimensions a) l (representation l a hk w)
    exact he.trans (congrArg Units.val hi)
  have hx : x ∈ hCommutant φ := hCentral_mem_commutant φ j b
  have hZ := hCentral_mem_center φ j b
  have hComm (y : RingQuotient (dimensions a) l) (hy : y ∈ hCommutant φ) : Commute y x :=
    congrArg Subtype.val (Subring.mem_center_iff.mp hZ ⟨y, hy⟩)
  obtain ⟨Z, hZq, hZH, hZC, hZF⟩ :=
    sign_lift (dimensions a) s r T l _ hInt x hx hxStar hxSq hComm
  refine ⟨Z, embedUnits_injective (dimensions a) l ?_, hZH, hZC, hZF⟩
  apply Units.ext
  rw [embedUnits_mk]
  exact hZq

theorem seq_sq_of_hermitian (Z : TracialUnitaryQuotient.Seqs (dimensions a))
    (hZ : ∀ i, (Z i).val.IsHermitian) : Z * Z = 1 := by
  funext i
  apply Subtype.ext
  change (Z i).val * (Z i).val = 1
  have h : (Z i).valᴴ * (Z i).val = 1 := Unitary.coe_star_mul_self (Z i)
  rw [(hZ i).eq] at h
  exact h

set_option synthInstance.maxHeartbeats 240000 in
-- Use the same rank-class model for the complete column family and marker.
theorem exists_actual_sign_family
    (hInt : HasInternalRankModel (dimensions a) s r T l
      (hCommutant (matrixRepresentation l a hk))) :
    ∃ (Z : Fin (n + 1 + 3) → TracialUnitaryQuotient.Seqs (dimensions a))
      (W : TracialUnitaryQuotient.Seqs (dimensions a)),
      (∀ j, TracialUnitaryQuotient.q l (dimensions a) (Z j) =
        representation l a hk (hIncl (n + 1) (hCentral (n + 1) j 1))) ∧
      TracialUnitaryQuotient.q l (dimensions a) W =
        TracialUnitaryQuotient.q l (dimensions a) (readMark a) ∧
      (∀ j, Z j * Z j = 1) ∧
      (∀ j i (c : J i → Bool), Commute (Z j i).val
        (cutProj (CenterRankClassInternal.A (dimensions a) s r T i) c)) ∧
      (∀ i (c : J i → Bool), Commute (W i).val
        (cutProj (CenterRankClassInternal.A (dimensions a) s r T i) c)) ∧
      (∀ j, ∃ f : ∀ i, J i → ℝ, Z j = TracialCenterSignRounding.signUnits (dimensions a)
        (CenterRankClassInternal.A (dimensions a) s r T) f) ∧
      (∃ f : ∀ i, J i → ℝ, W = TracialCenterSignRounding.signUnits (dimensions a)
        (CenterRankClassInternal.A (dimensions a) s r T) f) := by
  choose Z hZ hZH hZC hZF using fun j => exists_column_sign a l hk s r T hInt j 1
  obtain ⟨W, hW, _, hWC, hWF⟩ := exists_column_sign a l hk s r T hInt
    (topThree (n + 1) 0) FourRelatorCompiler.witness.polynomial
  refine ⟨Z, W, hZ, ?_, fun j => seq_sq_of_hermitian a (Z j) (hZH j), hZC, hWC, hZF, hWF⟩
  rw [hW, hCentral_marked, representation_word]
  rfl

end Papers.LowTotalDegree.BCSHalting.PrecisionRankClassSigns
