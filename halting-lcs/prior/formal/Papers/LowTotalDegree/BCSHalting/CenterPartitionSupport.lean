module
public import Papers.LowTotalDegree.BCSHalting.CenterHeldAgreement
public import Papers.LowTotalDegree.BCSHalting.UniformWordProjections
public import Papers.LowTotalDegree.BCSHalting.CornerWordLocalEnvelope
import Mathlib.Tactic

/-! A label partition of real center atoms gives an exact matrix
projection partition. Zero-mass blocks may be removed before choosing
rank-normalized corners. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterPartitionSupport
open Matrix Finset CenterSignRounding CenterMarkovBoundary WeightedCutHilbert
open UniformWordProjections CornerWordLocalEnvelope
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius
variable {J n Y S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype Y] [DecidableEq Y]
variable (A : Atoms J n)
local notation "M" => Matrix n n ℂ

def bits (label : J → Y) (y : Y) (i : J) : Bool := decide (label i = y)

def projection (label : J → Y) (y : Y) : M := cutProj A (bits label y)

theorem partition (label : J → Y) : Partition (projection A label) := by
  constructor
  · intro y
    have h := Matrix.posSemidef_conjTranspose_mul_self (projection A label y)
    change ((cutProj A (bits label y))ᴴ * cutProj A (bits label y)).PosSemidef at h
    rw [(cutProj_hermitian A _).eq, cutProj_sq] at h
    exact h
  · intro y
    exact cutProj_sq A _
  · intro y z hy
    unfold projection cutProj
    rw [form_mul]
    have hn : (fun i : J => indicator (bits label y) i * indicator (bits label z) i) =
        fun _ => 0 := by
      funext i
      by_cases he : label i = y
      · simp [bits, indicator, he, hy]
      · simp [bits, indicator, he]
    rw [hn]
    simp [form]
  · unfold projection cutProj form
    rw [Finset.sum_comm]
    have hh (i : J) : (∑ y, ((indicator (bits label y) i : ℝ) : ℂ) • A.p i) = A.p i := by
      rw [sum_eq_single (label i)]
      · simp [bits, indicator]
      · intro j _ hj
        simp [bits, indicator, Ne.symm hj]
      · simp
    simp_rw [hh, A.sum]

variable (q : Y → Matrix n n ℂ) [DecidablePred fun y => q y ≠ 0]
abbrev Live := {y : Y // q y ≠ 0}

omit [DecidableEq Y] in
theorem restrictPartition (hq : Partition q) : Partition (fun y : Live q => q y.val) := by
  classical
  refine ⟨fun y => hq.pos y.val, fun y => hq.idem y.val,
    fun y z hy => hq.orth y.val z.val (fun hh => hy (Subtype.ext hh)), ?_⟩
  rw [← Finset.sum_subtype (Finset.univ.filter (fun y => q y ≠ 0)) (by simp) q, sum_filter]
  calc
    _ = ∑ y, q y := by
      apply sum_congr rfl
      intro y _
      by_cases h : q y = 0 <;> simp [h]
    _ = _ := hq.sum_eq

omit [Fintype n] [DecidableEq n] [DecidableEq Y] in
theorem sum_live {T : Type} [AddCommMonoid T] (F : Y → T) (hF : ∀ y, q y = 0 → F y = 0) :
    (∑ y : Live q, F y.val) = ∑ y, F y := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun y => q y ≠ 0)) (by simp) F, sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : q y = 0 <;> simp [h, hF]

omit [DecidableEq n] [Fintype Y] [DecidableEq Y] [DecidablePred fun y => q y ≠ 0] in
theorem zero_mass (y : Y) (hy : q y = 0) : mass (q y) = 0 := by simp [hy, mass]

end Papers.LowTotalDegree.BCSHalting.CenterPartitionSupport
