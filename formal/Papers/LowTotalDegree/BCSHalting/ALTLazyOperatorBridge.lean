module

public import Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy
public import Papers.LowTotalDegree.BCSHalting.ComplexSpanAngle
public import Papers.LowTotalDegree.BCSHalting.LazyKazhdanGap
import Mathlib.Tactic

/-! The actual completed coordinate transition is the lazy
Hilbert-space conjugation operator of the verified energy calculation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTLazyOperatorBridge

open Filter ALTTracialTransition ALTTracialEnergy TracialHilbertAction
open ComplexSpanAngle LazyKazhdanGap
open scoped Topology

variable {k : Type} [Fintype k] [Nonempty k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

abbrev Op := L2 dim Ω →L[ℂ] L2 dim Ω

def unitAction : QuotUnits dim Ω →* unitary (Op dim Ω) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    (ofGroupIsometries (action dim Ω (MonoidHom.id (QuotUnits dim Ω))))

def unitRep (u : Units dim) : unitary (Op dim Ω) :=
  unitAction dim Ω (TracialUnitaryQuotient.q (↑Ω : Filter ℕ) dim u)

theorem unitRep_val (u : Units dim) :
    (unitRep dim Ω u : Op dim Ω) = completedConj dim Ω u := rfl

theorem unitRep_star_val (u : Units dim) :
    (star (unitRep dim Ω u) : Op dim Ω) = completedConj dim Ω u⁻¹ := by
  change (↑(star (unitRep dim Ω u)) : Op dim Ω) = _
  rw [Unitary.star_eq_inv]
  unfold unitRep
  rw [← map_inv, ← map_inv]
  exact unitRep_val dim Ω u⁻¹

set_option maxHeartbeats 800000 in
-- Resolve the ordered Hilbert endomorphism algebra of the completed tracial quotient.
theorem completedTransition_eq_lazy (U : k → Units dim) :
    completedTransition dim Ω U = lazy (fun g => unitRep dim Ω (U g)) := by
  let Q (g : k) := unitRep dim Ω (U g)
  let c : ℝ := (4 * (Fintype.card k : ℝ))⁻¹
  have ht (g : k) :
      star (1 - (Q g : Op dim Ω)) * (1 - (Q g : Op dim Ω)) =
        (2 : ℝ) • (1 : Op dim Ω) - ((Q g : Op dim Ω) + (star (Q g) : Op dim Ω)) := by
    simp only [star_sub, star_one, sub_mul, mul_sub, mul_one, one_mul]
    rw [Unitary.coe_star_mul_self]
    module
  change completedTransition dim Ω U = 1 - c • ∑ g,
    star (1 - (Q g : Op dim Ω)) * (1 - (Q g : Op dim Ω))
  simp_rw [ht, Finset.sum_sub_distrib]
  rw [smul_sub]
  have hh : c • (∑ _ : k, (2 : ℝ) • (1 : Op dim Ω)) = (1 / 2 : ℝ) • (1 : Op dim Ω) := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    dsimp [c]
    field_simp; norm_num
  rw [hh]
  calc
    completedTransition dim Ω U = (1 / 2 : ℝ) • (1 : Op dim Ω) +
        c • (∑ g, ((Q g : Op dim Ω) + star (Q g : Op dim Ω))) := by
      have hSum : (∑ g, ((Q g : Op dim Ω) + star (Q g : Op dim Ω))) =
          ∑ g, (completedConj dim Ω (U g) + completedConj dim Ω (U g)⁻¹) :=
        Finset.sum_congr rfl fun g _ =>
          congrArg₂ (· + ·) (unitRep_val dim Ω (U g)) (unitRep_star_val dim Ω (U g))
      rw [hSum]
      simp only [completedTransition, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      have hReal : (RCLike.ofReal (1 / 2) : ℂ) = 1 / 2 := by
        change (↑(1 / 2 : ℝ) : ℂ) = _
        norm_num
      have hC : (RCLike.ofReal c : ℂ) = (4 * (↑(Fintype.card k : ℝ) : ℂ))⁻¹ := by
        change (↑c : ℂ) = _
        simp [c]
      rw [hReal, hC]
      rfl
    _ = _ := by module

theorem completedEnergy_eq_form (U : k → Units dim) (x : L2 dim Ω) :
    (1 - completedTransition dim Ω U).reApplyInnerSelf x = completedEnergy dim Ω U x := by
  rw [completedTransition_eq_lazy]
  have h : 1 - lazy (fun g => unitRep dim Ω (U g)) = deficit (fun g => unitRep dim Ω (U g)) := by
    simp only [lazy, sub_sub_cancel]
  rw [h, deficit_energy]
  unfold completedEnergy
  simp only [unitRep_val]
  ring

end Papers.LowTotalDegree.BCSHalting.ALTLazyOperatorBridge
