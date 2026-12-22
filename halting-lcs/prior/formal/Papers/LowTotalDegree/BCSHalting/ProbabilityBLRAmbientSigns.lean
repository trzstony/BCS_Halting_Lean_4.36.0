module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAmbientCorrection
import Mathlib.Tactic

/-! Identify the concrete projection-algebra theorem with the manuscript's
self-adjoint involutions, their multiplication and Hamming distance. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAmbientSigns

open ProbabilityBLRAmbientProjections ProbabilityBLRAmbientCorrection
open ProbabilityBLRNormalMass
open scoped symmDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) [Fact (IsCommutative M)]

local instance : Algebra ℂ M := inferInstanceAs (Algebra ℂ M.toStarSubalgebra)
local instance (priority := 10000) : BooleanAlgebra (Proj M) := projectionBoolean M
local instance (priority := 10000) : PartialOrder (Proj M) := (projectionBoolean M).toPartialOrder
local instance (priority := 10000) : Preorder (Proj M) :=
  (projectionBoolean M).toPartialOrder.toPreorder
local instance (priority := 10000) : LE (Proj M) :=
  (projectionBoolean M).toPartialOrder.toPreorder.toLE

def fromProj (p : Proj M) : M := 1 - 2 * p.val

theorem fromProj_star (p : Proj M) : star (fromProj M p) = fromProj M p := by
  simp [fromProj, star_mul, projection_star M p, mul_comm p.val (2 : M)]

theorem fromProj_square (p : Proj M) : fromProj M p * fromProj M p = 1 := by
  unfold fromProj
  have hp : p.val * p.val = p.val := p.property
  linear_combination 4 * hp

theorem fromProj_injective : Function.Injective (fromProj M) := by
  intro p q h
  apply Subtype.ext
  let half : M := algebraMap ℂ M (1 / 2)
  have hhalf : half * 2 = 1 := by
    calc
      half * 2 = algebraMap ℂ M ((1 / 2 : ℂ) * 2) := by rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  have hh : (2 : M) * p.val = 2 * q.val := by
    unfold fromProj at h
    linear_combination -h
  have hc := congrArg (fun x : M => half * x) hh
  simpa only [← mul_assoc, hhalf, one_mul] using hc

/-- Every self-adjoint involution, in fact every involution in this
commutative algebra, is the sign of a unique projection. -/
theorem existsUnique_projection_of_sign (s : M) (hs : s * s = 1) :
    ∃! p : Proj M, fromProj M p = s := by
  let half : M := algebraMap ℂ M (1 / 2)
  have hhalf : (2 : M) * half = 1 := by
    calc
      2 * half = algebraMap ℂ M (2 * (1 / 2 : ℂ)) := by rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
  have hFac : (1 - s) * (1 - s) = 2 * (1 - s) := by
    linear_combination hs
  let a := half * (1 - s)
  have ha : IsIdempotentElem a := by
    change a * a = a
    calc
      a * a = half * (half * ((1 - s) * (1 - s))) := by unfold a; ring
      _ = half * (((2 : M) * half) * (1 - s)) := by rw [hFac]; ring
      _ = a := by rw [hhalf, one_mul]
  let p : Proj M := ⟨a, ha⟩
  have hp : fromProj M p = s := by
    change 1 - 2 * (half * (1 - s)) = s
    rw [← mul_assoc, hhalf, one_mul, sub_sub_cancel]
  exact ⟨p, hp, fun q hq => fromProj_injective M (hq.trans hp.symm)⟩

theorem symmDiff_val (p q : Proj M) :
    (p ∆ q).val = p.val + q.val - 2 * (p.val * q.val) := by
  have hhD : Disjoint (p \ q) (q \ p) := disjoint_sdiff_sdiff
  have hh : (p \ q).val * (q \ p).val = 0 :=
    congrArg (fun u : Proj M => u.val) (disjoint_iff.mp hhD)
  rw [symmDiff_def]
  change (p \ q).val + (q \ p).val - (p \ q).val * (q \ p).val = _
  rw [hh, sub_zero]
  change p.val * (1 - q.val) + q.val * (1 - p.val) = _
  ring

theorem fromProj_symmDiff (p q : Proj M) :
    fromProj M (p ∆ q) = fromProj M p * fromProj M q := by
  unfold fromProj
  rw [symmDiff_val]
  ring

theorem fromProj_action {G : Type*} [Group G] (α : G →* (M ≃+* M)) (g : G) (p : Proj M) :
    fromProj M (projectionAction M α g p) = α g (fromProj M p) := by
  unfold fromProj
  rw [projectionAction_val, map_sub, map_one, map_mul, map_ofNat]

theorem sign_hamming_eq_trace (τ : FaithfulNormalTrace M) (p q : Proj M) :
    massR (projectionNormalMass M τ) (p ∆ q) =
      (τ.trace (star (fromProj M p - fromProj M q) * (fromProj M p - fromProj M q))).re / 4 := by
  have h (a : Proj M) : a.val * a.val = a.val := a.property
  have he : star (fromProj M p - fromProj M q) * (fromProj M p - fromProj M q) =
      (4 : ℂ) • (p ∆ q).val := by
    rw [star_sub, fromProj_star, fromProj_star, Algebra.smul_def, map_ofNat, symmDiff_val]
    unfold fromProj
    linear_combination 4 * h p + 4 * h q
  rw [he, map_smul, smul_eq_mul]
  change (ENNReal.ofReal (projectionMassR M τ (p ∆ q))).toReal = _
  rw [ENNReal.toReal_ofReal (projectionMassR_nonneg M τ _)]
  simp [projectionMassR, Complex.mul_re]

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAmbientSigns
