module

public import Papers.LowTotalDegree.BCSHalting.TracialUnitaryQuotient
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-! Algebraic tracial matrix quotient for variable finite dimensions.
Uniform boundedness is stated in terms of left and right multiplication
on Frobenius space. This form is directly usable for matrix cut estimates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient

open Matrix Filter Topology SlofstraSixRows
open BaseRestrictionGap (U)
open scoped Matrix.Norms.Frobenius

variable {ι : Type} (dim : ι → ℕ)

abbrev M (i : ι) := Matrix (Fin (dim i)) (Fin (dim i)) ℂ
abbrev Seqs := (i : ι) → M dim i

/-- Uniform bounds for left and right multiplication on Frobenius space. -/
def Bounded (A : Seqs dim) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i (X : M dim i), ‖A i * X‖ ≤ K * ‖X‖ ∧ ‖X * A i‖ ≤ K * ‖X‖

def boundedRing : Subring (Seqs dim) where
  carrier := {A | Bounded dim A}
  zero_mem' := ⟨0, le_rfl, fun i X => by simp⟩
  one_mem' := ⟨1, zero_le_one, fun i X => by simp⟩
  add_mem' := by
    rintro A B ⟨K, hK, hA⟩ ⟨L, hL, hB⟩
    refine ⟨K + L, add_nonneg hK hL, fun i X => ?_⟩
    change ‖(A i + B i) * X‖ ≤ _ ∧ ‖X * (A i + B i)‖ ≤ _
    simp only [add_mul, mul_add, add_mul K L]
    exact ⟨(norm_add_le _ _).trans (add_le_add (hA i X).1 (hB i X).1),
      (norm_add_le _ _).trans (add_le_add (hA i X).2 (hB i X).2)⟩
  neg_mem' := by
    rintro A ⟨K, hK, hA⟩
    refine ⟨K, hK, fun i X => ?_⟩
    change ‖(-A i) * X‖ ≤ _ ∧ ‖X * (-A i)‖ ≤ _
    simpa only [neg_mul, mul_neg, norm_neg] using hA i X
  mul_mem' := by
    rintro A B ⟨K, hK, hA⟩ ⟨L, hL, hB⟩
    refine ⟨K * L, mul_nonneg hK hL, fun i X => ?_⟩
    change ‖(A i * B i) * X‖ ≤ _ ∧ ‖X * (A i * B i)‖ ≤ _
    constructor
    · rw [mul_assoc, mul_assoc]
      exact (hA i (B i * X)).1.trans (mul_le_mul_of_nonneg_left (hB i X).1 hK)
    · rw [← mul_assoc]
      exact (hB i (X * A i)).2.trans
        ((mul_le_mul_of_nonneg_left (hA i X).2 hL).trans_eq (by ring))

abbrev BSeq := ↥(boundedRing dim)

/-- The normalized trace-two norm used to quotient. -/
def norm₂ (i : ι) (A : M dim i) : ℝ :=
  ‖A‖ / Real.sqrt (dim i)

theorem norm₂_nonneg (i : ι) (A : M dim i) : 0 ≤ norm₂ dim i A := by
  unfold norm₂
  positivity

theorem norm₂_zero (i : ι) : norm₂ dim i 0 = 0 := by simp [norm₂]

theorem norm₂_add (i : ι) (A B : M dim i) :
    norm₂ dim i (A + B) ≤ norm₂ dim i A + norm₂ dim i B := by
  rw [norm₂, norm₂, norm₂, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem norm₂_mul_bounds (i : ι) (A X : M dim i) {K : ℝ}
    (h : ‖A * X‖ ≤ K * ‖X‖ ∧ ‖X * A‖ ≤ K * ‖X‖) :
    norm₂ dim i (A * X) ≤ K * norm₂ dim i X ∧
      norm₂ dim i (X * A) ≤ K * norm₂ dim i X := by
  simp only [norm₂, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right h.1 (Real.sqrt_nonneg _),
    div_le_div_of_nonneg_right h.2 (Real.sqrt_nonneg _)⟩

theorem bounded_adjoint {A : Seqs dim} (hA : Bounded dim A) :
    Bounded dim (fun i => (A i)ᴴ) := by
  obtain ⟨K, hK, hA⟩ := hA
  refine ⟨K, hK, fun i X => ?_⟩
  have h := hA i Xᴴ
  constructor
  · calc
      _ = ‖(Xᴴ * A i)ᴴ‖ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = ‖Xᴴ * A i‖ := Matrix.frobenius_norm_conjTranspose _
      _ ≤ _ := by simpa only [Matrix.frobenius_norm_conjTranspose] using h.2
  · calc
      _ = ‖(A i * Xᴴ)ᴴ‖ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = ‖A i * Xᴴ‖ := Matrix.frobenius_norm_conjTranspose _
      _ ≤ _ := by simpa only [Matrix.frobenius_norm_conjTranspose] using h.1

variable (ω : Filter ι)

def Null (A : BSeq dim) : Prop := Tendsto (fun i => norm₂ dim i (A.val i)) ω (𝓝 0)

theorem null_mul (A B : BSeq dim) (hB : Null dim ω B) :
    Null dim ω (A * B) ∧ Null dim ω (B * A) := by
  obtain ⟨K, _, hA⟩ := A.property
  have hlim : Tendsto (fun i => K * norm₂ dim i (B.val i)) ω (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hB
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro i
      exact norm₂_nonneg dim i _
    · intro i
      exact (norm₂_mul_bounds dim i _ _ (hA i (B.val i))).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro i
      exact norm₂_nonneg dim i _
    · intro i
      exact (norm₂_mul_bounds dim i _ _ (hA i (B.val i))).2

/-- The seminorm-null sequences form a two-sided ideal. -/
def nullIdeal : Ideal (BSeq dim) where
  carrier := {A | Null dim ω A}
  zero_mem' := by
    change Tendsto (fun i => norm₂ dim i 0) ω (𝓝 0)
    simpa only [norm₂_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
  add_mem' {A B} hA hB := by
    change Null dim ω A at hA
    change Null dim ω B at hB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hA.add hB) ?_ ?_
    · intro i
      exact norm₂_nonneg dim i _
    · intro i
      exact norm₂_add dim i _ _
  smul_mem' A B hB := (null_mul dim ω A B hB).1

instance : (nullIdeal dim ω).IsTwoSided where
  mul_mem_of_left B hA := (null_mul dim ω B _ hA).2

abbrev RingQuotient := BSeq dim ⧸ nullIdeal dim ω

def q : BSeq dim →+* RingQuotient dim ω := Ideal.Quotient.mk _

theorem q_eq_iff (A B : BSeq dim) :
    q dim ω A = q dim ω B ↔
      Tendsto (fun i => norm₂ dim i (A.val i - B.val i)) ω (𝓝 0) :=
  Ideal.Quotient.mk_eq_mk_iff_sub_mem A B

theorem null_adjoint {A : BSeq dim} (hA : Null dim ω A) :
    Null dim ω ⟨fun i => (A.val i)ᴴ, bounded_adjoint dim A.property⟩ := by
  simpa only [Null, norm₂, Matrix.frobenius_norm_conjTranspose] using hA

/-- Every unitary sequence belongs to the bounded matrix ring. -/
def unitaryMatrix (A : TracialUnitaryQuotient.Seqs dim) : BSeq dim :=
  ⟨fun i => (A i).val, ⟨1, zero_le_one, fun i X => by
    rw [one_mul, frobenius_unitary_mul, frobenius_mul_unitary]
    exact ⟨le_rfl, le_rfl⟩⟩⟩

theorem q_unitaryMatrix_eq_iff (A B : TracialUnitaryQuotient.Seqs dim) :
    q dim ω (unitaryMatrix dim A) = q dim ω (unitaryMatrix dim B) ↔
      TracialUnitaryQuotient.q ω dim A = TracialUnitaryQuotient.q ω dim B := by
  rw [q_eq_iff, TracialUnitaryQuotient.q_eq_iff]
  simp only [unitaryMatrix, norm₂, hsDistance, Fintype.card_fin]

end Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient
