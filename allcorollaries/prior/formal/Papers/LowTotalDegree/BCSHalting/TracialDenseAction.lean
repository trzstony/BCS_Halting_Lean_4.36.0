module

public import Papers.LowTotalDegree.BCSHalting.TracialHilbertCore
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
import Mathlib.Tactic

/-! Exact conjugation acts by complex-linear isometries on the dense
tracial pre-Hilbert matrix quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialDenseAction

open Filter TracialMatrixQuotient TracialLimitFunctional
open TracialQuotientAction TracialActionGeometry
open TracialUnitaryQuotient (GroupQuotient)
open scoped InnerProductSpace

variable {ι G : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)

abbrev E := RingQuotient dim (Ω : Filter ι)

instance coreInst : InnerProductSpace.Core ℂ (E dim Ω) :=
  TracialHilbertCore.core dim Ω

instance normedAmbient : NormedAddCommGroup (E dim Ω) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := E dim Ω)

instance ambientInner : InnerProductSpace ℂ (E dim Ω) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (E dim Ω))

theorem inner_eq_trace (a b : E dim Ω) :
    ⟪a, b⟫_ℂ = traceFun dim Ω (star a * b) := rfl

set_option maxHeartbeats 1400000 in
-- Instantiate the complex scalar and norm through two separate quotient constructions.
def actionIso [Monoid G] (φ : G →* GroupQuotient Ω dim) (g : G) : E dim Ω →ₗᵢ[ℂ] E dim Ω where
  toFun a := exactAction dim (↑Ω : Filter ι) φ g a
  map_add' a b := (exactAction dim (↑Ω : Filter ι) φ g).map_add a b
  map_smul' c a := by
    simp only [RingHom.id_apply, exactAction_apply, mul_smul_comm, smul_mul_assoc]
  norm_map' a := by
    let A := exactAction dim (↑Ω : Filter ι) φ g
    change Real.sqrt (traceFun dim Ω (star (A a) * A a)).re =
      Real.sqrt (traceFun dim Ω (star a * a)).re
    have hS : A (star a) = star (A a) := exactAction_star dim (↑Ω : Filter ι) φ g a
    rw [← hS, ← A.map_mul]
    let u := embedUnits dim (↑Ω : Filter ι) (φ g)
    change Real.sqrt (traceFun dim Ω (u.val * (star a * a) * u.inv)).re = _
    rw [trace_unit_conjugation]

def actionOnDense [Monoid G] (φ : G →* GroupQuotient Ω dim) :
    G →* (E dim Ω →ₗᵢ[ℂ] E dim Ω) where
  toFun := actionIso dim Ω φ
  map_one' := by
    apply LinearIsometry.ext
    intro a
    change (exactAction dim (↑Ω : Filter ι) φ 1) a = a
    rw [map_one, RingAut.one_apply]
  map_mul' f g := by
    apply LinearIsometry.ext
    intro a
    change (exactAction dim (↑Ω : Filter ι) φ (f * g)) a =
      (exactAction dim (↑Ω : Filter ι) φ f) ((exactAction dim (↑Ω : Filter ι) φ g) a)
    rw [map_mul, RingAut.mul_apply]


end Papers.LowTotalDegree.BCSHalting.TracialDenseAction
