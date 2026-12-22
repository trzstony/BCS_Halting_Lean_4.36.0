module

public import Papers.LowTotalDegree.BCSHalting.ALTPeelAggregate
public import Papers.LowTotalDegree.BCSHalting.ALTCornerUnitarySplit
public import Papers.LowTotalDegree.BCSHalting.ALTComplexCheeger
import Mathlib.Tactic

/-! The physical corner and its finite-dimensional Cheeger coordinates.
The unitary pair itself is the literal original-space identity-extension
construction; coordinates are used only for the scalar spectral estimate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCornerGapFrame

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea ALTSpectralRankTrace
open ALTTraceCoverage ALTProjectionThreshold ALTPartitionRound ALTRectEnergy
open ALTActualStack CornerWordTransport ALTLowTransport
open ALTLocalPeeling ALTPeelAggregate ALTCornerUnitarySplit
open ALTSpectralCheeger ALTComplexCheeger
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ
local notation "comm" => ALTResolventAlgebra.commutator

omit [DecidableEq d] in
theorem exists_rank_frame (e : M) (he : IsProj e) :
    ∃ J : Matrix d (Fin e.rank) ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = e := by
  classical
  have hT : e.trace.re = (e.rank : ℝ) := (rank_proj_trace e he.1 he.2).symm
  obtain ⟨J, hJI, heJ⟩ := he.exists_isometry (Fin e.rank) (by rw [Fintype.card_fin, hT])
  refine ⟨J, hJI, IsProj.eq_of_le_of_trace he (isProj_of_isometry hJI) ?_ ?_⟩
  · rw [← Matrix.mul_assoc, heJ]
  · rw [trace_mul_conjTranspose_self hJI, Fintype.card_fin]
    exact Complex.ext (by simp [hT]) (by simp [psd_trace_im he.posSemidef])

variable {r : ℕ}
local notation "C" => Matrix (Fin r) (Fin r) ℂ
local notation "F" => Matrix d (Fin r) ℂ

def lift (J : F) (X : C) : M := J * X * Jᴴ

def pull (J : F) (X : M) : C := Jᴴ * X * J

omit [DecidableEq d] in
theorem lift_mul (J : F) (hJ : Jᴴ * J = 1) (X Y : C) :
    lift J (X * Y) = lift J X * lift J Y := by
  unfold lift
  calc
    _ = J * (X * ((Jᴴ * J) * Y)) * Jᴴ := by rw [hJ, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

omit [Fintype d] [DecidableEq d] in
theorem lift_adjoint (J : F) (X : C) : (lift J X)ᴴ = lift J Xᴴ := by
  simp only [lift, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype d] [DecidableEq d] in
theorem lift_sub (J : F) (X Y : C) : lift J (X - Y) = lift J X - lift J Y := by
  rw [lift, Matrix.mul_sub, Matrix.sub_mul]
  rfl

omit [DecidableEq d] in
theorem lift_trace (J : F) (hJ : Jᴴ * J = 1) (X : C) :
    (lift J X).trace = X.trace := by
  rw [lift, Matrix.trace_mul_comm (J * X) Jᴴ, ← Matrix.mul_assoc Jᴴ J X, hJ, Matrix.one_mul]

omit [DecidableEq d] in
theorem lift_proj (J : F) (e : M) (he : IsProj e) (hJ : Jᴴ * J = 1) (hE : J * Jᴴ = e)
    (Q : C) (hQ : IsProj Q) : IsProj (lift J Q) ∧ lift J Q ≤ e := by
  have h : IsProj (lift J Q) := ⟨by rw [lift_adjoint, hQ.1], by rw [← lift_mul J hJ, hQ.2]⟩
  refine ⟨h, ALTOrthogonalPieces.subprojection_le e _ he h ?_⟩
  rw [← hE, lift]
  calc
    _ = ((J * (Jᴴ * J)) * Q) * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJ, Matrix.mul_one]

theorem lift_norm_sq (J : F) (hJ : Jᴴ * J = 1) (X : C) :
    ‖lift J X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_sq_trace, frobenius_sq_trace, lift_adjoint, ← lift_mul J hJ, lift_trace J hJ]

omit [DecidableEq d] in
theorem lift_rank (J : F) (hJ : Jᴴ * J = 1) (e : M) (he : IsProj e) (hE : J * Jᴴ = e)
    (Q : C) (hQ : IsProj Q) :
    (lift J Q).rank = Q.rank := by
  have h := (lift_proj J e he hJ hE Q hQ).1
  apply Nat.cast_injective (R := ℝ)
  rw [rank_proj_trace _ h.1 h.2, rank_proj_trace _ hQ.1 hQ.2]
  unfold traceR
  rw [lift_trace J hJ]

omit [DecidableEq d] in
theorem lift_pull_eq (J : F) (e X : M) (hE : J * Jᴴ = e)
    (hEX : e * X = X) (hXE : X * e = X) : lift J (pull J X) = X := by
  unfold lift pull
  calc
    _ = (J * Jᴴ) * X * (J * Jᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hE, hEX, hXE]

omit [DecidableEq d] in
theorem lift_cornerCoordinates (J : F) (e : M) (hJ : Jᴴ * J = 1) (hE : J * Jᴴ = e)
    (V : CornerUnitary e) :
    lift J (cornerCoordinates J hJ hE V : C) = V.val :=
  lift_pull_eq J e V.val hE V.left V.right

variable {k : Type} [Fintype k] [Nonempty k]

def PairEnergy (V : k × Bool → M) (X : M) : ℝ :=
  (∑ j, ‖comm (V j) X‖ ^ 2) / denom d (k × Bool)

def pairChoose {e : M} (P N : k → CornerUnitary e) (j : k × Bool) : CornerUnitary e :=
  if j.2 then P j.1 else N j.1

theorem average_comm_sq (A B C₀ X : M)
    (h : (1 / 2 : ℝ) • (A + B) = C₀) :
    ‖comm C₀ X‖ ^ 2 ≤ (1 / 2) * (‖comm A X‖ ^ 2 + ‖comm B X‖ ^ 2) := by
  have hBern : comm C₀ X = (1 / 2 : ℝ) • (comm A X + comm B X) := by
    rw [← h]
    unfold ALTResolventAlgebra.commutator
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hBern, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
  have hh := norm_add_sq (comm A X) (comm B X)
  nlinarith only [hh]

theorem compressed_le_pair (U : k → unitary M) (e : M)
    (P N : k → CornerUnitary e)
    (hm : ∀ j, (1 / 2 : ℝ) • ((P j).val + (N j).val) = e * (U j : M) * e)
    (X : M) :
    compressedEnergy U e X ≤ PairEnergy (fun j => (pairChoose P N j).val) X := by
  unfold compressedEnergy PairEnergy denom
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_bool]
  simp only [Fintype.sum_bool, pairChoose, Bool.false_eq_true, ite_false, ite_true]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    average_comm_sq (P j).val (N j).val (e * (U j : M) * e) X (hm j)
  rw [← Finset.mul_sum] at h
  have hd : 0 ≤ (4 : ℝ) * Fintype.card k * Fintype.card d := by positivity
  refine (div_le_div_of_nonneg_right h hd).trans_eq ?_
  by_cases hD : Fintype.card d = 0
  · simp [hD]
  · have hdd : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast hD
    have hkk : (Fintype.card k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

omit [Nonempty k] in
theorem pair_frame_scale [Nonempty d] [Nonempty (Fin r)]
    (J : F) (e : M) (hJ : Jᴴ * J = 1) (hE : J * Jᴴ = e)
    (V : k × Bool → CornerUnitary e) (Q : C) :
    PairEnergy (fun j => (V j).val) (lift J Q) =
      ((r : ℝ) / Fintype.card d) *
        normalizedEnergy (fun j => cornerCoordinates J hJ hE (V j)) Q := by
  let W := fun j => cornerCoordinates J hJ hE (V j)
  have he (j : k × Bool) : lift J (comm (W j : C) Q) = comm (V j).val (lift J Q) := by
    unfold ALTResolventAlgebra.commutator
    rw [lift_sub, lift_mul J hJ, lift_mul J hJ, lift_cornerCoordinates J e hJ hE]
  unfold PairEnergy normalizedEnergy energy
  simp_rw [← he, lift_norm_sq J hJ]
  unfold denom
  have hr : (r : ℝ) ≠ 0 := by
    have hv : 0 < (Fintype.card (Fin r)) := Fintype.card_pos
    simpa only [Fintype.card_fin, Nat.cast_ne_zero] using hv.ne'
  simp only [Fintype.card_fin]
  by_cases hm : Fintype.card (k × Bool) = 0
  · simp [hm]
  · have hm' : (Fintype.card (k × Bool) : ℝ) ≠ 0 := by exact_mod_cast hm
    have hd : (Fintype.card d : ℝ) ≠ 0 := by positivity
    field_simp
    rfl

omit [DecidableEq d] in
theorem trace_frame_scale [Nonempty d] [Nonempty (Fin r)] (J : F)
    (hJ : Jᴴ * J = 1) (X : C) :
    normalizedTrace (lift J X) = ((r : ℝ) / Fintype.card d) * normalizedTrace X := by
  unfold normalizedTrace
  rw [lift_trace J hJ, Fintype.card_fin]
  have hv : 0 < Fintype.card (Fin r) := Fintype.card_pos
  have hr : (r : ℝ) ≠ 0 := by simpa only [Fintype.card_fin, Nat.cast_ne_zero] using hv.ne'
  have hd : (Fintype.card d : ℝ) ≠ 0 := by positivity
  field_simp

theorem corner_pair_frame_gap [Nonempty d] [Nonempty (Fin r)]
    (U : k → unitary M) (e : M) (he : IsProj e) (c : ℝ)
    (J : F) (hJ : Jᴴ * J = 1) (hE : J * Jᴴ = e)
    (hSize : r = e.rank) (hLoc : LocallyExpands U e c)
    (P N : k → CornerUnitary e)
    (hMean : ∀ j, (1 / 2 : ℝ) • ((P j).val + (N j).val) = e * (U j : M) * e) :
    ProjectionExpansion (fun j => cornerCoordinates J hJ hE (pairChoose P N j)) (c / 16) := by
  intro Q hQ hHalf
  have hLift := lift_proj J e he hJ hE Q hQ
  have hR := lift_rank J hJ e he hE Q hQ
  have hHalf' : 2 * (lift J Q).rank ≤ e.rank := by
    rw [hR, ← hSize]
    simpa only [Fintype.card_fin] using hHalf
  have hBound :=
    hLoc (lift J Q) hLift.1 hLift.2 ((rank_half_iff (lift J Q) e hLift.1 he).mp hHalf')
  have hPair := compressed_le_pair U e P N hMean (lift J Q)
  rw [trace_frame_scale J hJ] at hBound
  rw [pair_frame_scale J e hJ hE (pairChoose P N) Q] at hPair
  have hr0 : 0 < (Fintype.card (Fin r) : ℝ) := by positivity
  have hr : (0 : ℝ) < r := by rwa [Fintype.card_fin] at hr0
  have hScale : 0 < (r : ℝ) / Fintype.card d := by positivity
  apply (mul_le_mul_iff_of_pos_left hScale).mp
  rw [mul_left_comm ((r : ℝ) / Fintype.card d)]
  exact hBound.trans hPair

omit [Fintype d] [DecidableEq d] in
theorem lift_complex_smul (J : F) (z : ℂ) (X : C) :
    lift J (z • X) = z • lift J X := by
  unfold lift
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq d] in
theorem lift_centered (J : F) (e X : M) (hJ : Jᴴ * J = 1)
    (hE : J * Jᴴ = e) (hEX : e * X = X) (hXE : X * e = X) :
    lift J ((pull J X) - scalarTrace (pull J X) • (1 : C)) =
      X - (X.trace / r) • e := by
  have hX := lift_pull_eq J e X hE hEX hXE
  have hTrace := lift_trace J hJ (pull J X)
  rw [hX] at hTrace
  rw [lift_sub, lift_complex_smul, hX, scalarTrace, ← hTrace, Fintype.card_fin]
  unfold lift
  rw [Matrix.mul_one, hE]

set_option maxHeartbeats 1000000 in
-- The equality of two normalized energies keeps the dimensions explicit.
theorem exact_corner_pair_gap [Nonempty d]
    (U : k → unitary M) (e : M) (he : IsProj e) (he0 : e ≠ 0)
    (c : ℝ) (hc : 0 ≤ c) (hLoc : LocallyExpands U e c) :
    ∃ P N : k → CornerUnitary e,
      (∀ j, (1 / 2 : ℝ) • ((P j).val + (N j).val) = e * (U j : M) * e) ∧
      (∀ j, ‖(P j).val - e * (U j : M) * e‖ ^ 2 =
        traceR (e - (e * (U j : M) * e)ᴴ * (e * (U j : M) * e))) ∧
      (∀ j, ‖(N j).val - e * (U j : M) * e‖ ^ 2 =
        traceR (e - (e * (U j : M) * e)ᴴ * (e * (U j : M) * e))) ∧
      ∀ X : M, e * X = X → X * e = X →
        (c / 16) ^ 2 * (‖X - (X.trace / e.rank) • e‖ ^ 2 / Fintype.card d) ≤
          PairEnergy (fun j => (pairChoose P N j).val) X := by
  choose P N hPN using fun j : k => exists_corner_split (U j) e he
  have hm (j : k) := (hPN j).1
  refine ⟨P, N, hm, fun j => (hPN j).2.1, fun j => (hPN j).2.2, ?_⟩
  intro X hEX hXE
  let r := e.rank
  have hr : 0 < r := by
    have hT : 1 ≤ traceR e :=
      ALTMaximalBadFamily.trace_ge_one ⟨he.1, he.2⟩ he0
    rw [← rank_proj_trace e he.1 he.2] at hT
    have h : (0 : ℝ) < e.rank := zero_lt_one.trans_le hT
    exact_mod_cast h
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  obtain ⟨J, hJ, hE⟩ := exists_rank_frame e he
  let V := pairChoose P N
  let W := fun j => cornerCoordinates J hJ hE (V j)
  have hP := corner_pair_frame_gap U e he c J hJ hE rfl hLoc P N hm
  have hGap := complex_gap W (c / 16) (by positivity) hP (pull J X)
  have hX := lift_pull_eq J e X hE hEX hXE
  have hZ := lift_centered J e X hJ hE hEX hXE
  have hNorm := lift_norm_sq J hJ (pull J X - scalarTrace (pull J X) • 1)
  rw [hZ] at hNorm
  have hPair := pair_frame_scale J e hJ hE V (pull J X)
  rw [hX] at hPair
  change _ ≤ PairEnergy (fun j => (V j).val) X
  rw [hPair, hNorm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hGap (by positivity))
  rw [Fintype.card_fin]
  have hr' : (e.rank : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd : (Fintype.card d : ℝ) ≠ 0 := by positivity
  field_simp [hr']

end Papers.LowTotalDegree.BCSHalting.ALTCornerGapFrame
