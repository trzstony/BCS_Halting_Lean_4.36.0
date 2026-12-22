module

public import Papers.LowTotalDegree.BCSHalting.ALTTracialScalarApprox
public import Papers.LowTotalDegree.BCSHalting.ALTBoundedScalarPinch
public import Papers.LowTotalDegree.BCSHalting.ALTActualPinchTwirl
import Mathlib.Tactic

/-! ALT Corollary 5.1, MASA assertion, on the actual coordinate lifts.
Coordinate-dependent signs remove the off-diagonal part; the exact uniform
gap forces the remaining diagonal blocks to be scalar. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualMASA

open Matrix Filter TracialMatrixQuotient TracialActionGeometry
open ALTTracialTransition ALTFiniteExpandingPartition ALTCoordinateQuotient
open ALTTracialScalarApprox ALTBoundedScalarPinch
open UniformWordProjections ALTActualPinchTwirl CenterBoundedTwirl
open scoped Topology ComplexOrder

variable {k : Type} [Fintype k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ) (U : k → Units dim)
variable (gap : ℝ) (β : ℕ → ℝ)
variable (D : ∀ i, ExpandingPartition (fun j => U j i) gap (β i))

abbrev I (i : ℕ) := Fin (D i).kept ⊕ Fin (D i).discarded

theorem blockPartition (i : ℕ) : Partition (D i).block :=
  ⟨fun j => ((D i).block_projection j).posSemidef,
   fun j => ((D i).block_projection j).2, (D i).block_orthogonal, (D i).block_sum⟩

def Diagonal (x : RingQuotient dim Ω) : Prop :=
  ∃ X : BSeq dim, q dim Ω X = x ∧
    ∃ a : ∀ i, I dim U gap β D i → ℂ,
      ∀ i, X.val i = complexWeighted (D i).block (a i)

theorem diagonal_commutes_generators (hβ : Tendsto β Ω (𝓝 0))
    (x : RingQuotient dim Ω) (hX : Diagonal dim Ω U gap β D x) (j : k) :
    Commute (q dim Ω (unitaryMatrix dim (U j))) x := by
  obtain ⟨X, rfl, a, ha⟩ := hX
  rw [coordinate_unitary_class dim Ω U gap β hβ D (j, false)]
  let V := unitaryMatrix dim (fun i => (D i).units (j, false))
  have hm : V * X = X * V := by
    apply Subtype.ext
    funext i
    change ((D i).units (j, false) : M dim i) * X.val i =
      X.val i * ((D i).units (j, false) : M dim i)
    rw [ha i, complexWeighted, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_smul_comm, smul_mul_assoc, (D i).reduce]
  change q dim Ω V * q dim Ω X = q dim Ω X * q dim Ω V
  calc
    _ = q dim Ω (V * X) := ((q dim (↑Ω : Filter ℕ)).map_mul' V X).symm
    _ = q dim Ω (X * V) := congrArg (q dim (↑Ω : Filter ℕ)) hm
    _ = _ := (q dim (↑Ω : Filter ℕ)).map_mul' X V

theorem diagonal_of_commuting [Nonempty k] (hGap : 0 < gap) (hβ : Tendsto β Ω (𝓝 0))
    (X : BSeq dim)
    (hU : ∀ j, Commute (q dim Ω (unitaryMatrix dim (U j))) (q dim Ω X))
    (hD : ∀ y, Diagonal dim Ω U gap β D y → Commute y (q dim Ω X)) :
    Diagonal dim Ω U gap β D (q dim Ω X) := by
  let V (i : ℕ) (s : I dim U gap β D i → Bool) : unitary (M dim i) :=
    signedUnit (D i).block (blockPartition dim U gap β D i) s
  have hd (s : ∀ i, I dim U gap β D i → Bool) :
      Diagonal dim Ω U gap β D (q dim Ω (unitaryMatrix dim (fun i => V i (s i)))) := by
    refine ⟨_, rfl, fun i j => (Cslib.BitString.signVal (s i j) : ℂ), ?_⟩
    intro i
    change ALTActualPinchTwirl.partitionSign (D i).block (s i) = _
    simp only [ALTActualPinchTwirl.partitionSign, UniformWordProjections.weighted, complexWeighted,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  have hp := eq_twirl_of_commute dim V Ω X (fun s => hD _ (hd s))
  let Y := scalarLift dim (fun i => (D i).block) (blockPartition dim U gap β D) X
  have hY : q dim Ω (twirl dim V X) = q dim Ω Y := by
    apply (q_eq_iff dim Ω _ _).mpr
    have hEq (i : ℕ) : (twirl dim V X).val i =
        ALTScalarPinchEstimate.pinch (D i).block (X.val i) :=
      pinch_twirl (D i).block (blockPartition dim U gap β D i) (X.val i)
    simp_rw [hEq]
    exact scalar_approximation_of_finite_lifts dim Ω U gap hGap β D hβ X hU
  exact ⟨Y, hY.symm.trans hp.symm, fun i j => (((D i).block j) * X.val i * ((D i).block j)).trace /
    ((D i).block j).rank, fun _ => rfl⟩

end Papers.LowTotalDegree.BCSHalting.ALTActualMASA
