module
public import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic

/-! Units of the algebraic ultraproduct have coordinatewise unit
representatives after arbitrary replacement off a large set. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.AlgebraicGermUnits
open Filter
variable {ι A : Type} [Monoid A] (ω : Filter ι)

def unitsToGerm : Germ ω Aˣ →* (Germ ω A)ˣ where
  toFun x :=
    { val := Germ.map (fun u : Aˣ => u.val) x
      inv := Germ.map (fun u : Aˣ => u.inv) x
      val_inv := by
        induction x using Germ.inductionOn with
        | _ f =>
          apply Germ.coe_eq.mpr
          exact Eventually.of_forall fun i => (f i).val_inv
      inv_val := by
        induction x using Germ.inductionOn with
        | _ f =>
          apply Germ.coe_eq.mpr
          exact Eventually.of_forall fun i => (f i).inv_val }
  map_one' := by ext; rfl
  map_mul' x y := by
    induction x using Germ.inductionOn with
    | _ f =>
      induction y using Germ.inductionOn with
      | _ g => ext; rfl

theorem injective : Function.Injective (unitsToGerm (A := A) ω) := by
  intro x y h
  induction x using Germ.inductionOn with
  | _ f =>
    induction y using Germ.inductionOn with
    | _ g =>
      have he : ((fun i => (f i : A)) : Germ ω A) = fun i => (g i : A) :=
        congrArg Units.val h
      exact Germ.coe_eq.mpr ((Germ.coe_eq.mp he).mono fun _ hi => Units.ext hi)

theorem surjective : Function.Surjective (unitsToGerm (A := A) ω) := by
  classical
  intro u
  obtain ⟨f, hf⟩ := Quotient.exists_rep u.val
  obtain ⟨g, hg⟩ := Quotient.exists_rep u.inv
  have hfg : ((f * g : ι → A) : Germ ω A) = 1 := by
    rw [Germ.coe_mul]
    rw [show (f : Germ ω A) = u.val from hf, show (g : Germ ω A) = u.inv from hg]
    exact u.val_inv
  have hgf : ((g * f : ι → A) : Germ ω A) = 1 := by
    rw [Germ.coe_mul]
    rw [show (g : Germ ω A) = u.inv from hg, show (f : Germ ω A) = u.val from hf]
    exact u.inv_val
  let v (i : ι) : Aˣ :=
    if h : f i * g i = 1 ∧ g i * f i = 1 then
      ⟨f i, g i, h.1, h.2⟩
    else 1
  refine ⟨v, Units.ext ?_⟩
  change ((fun i => (v i : A)) : Germ ω A) = u.val
  rw [← hf]
  apply Germ.coe_eq.mpr
  filter_upwards [Germ.coe_eq.mp hfg,Germ.coe_eq.mp hgf] with i h₁ h₂
  change f i * g i = 1 at h₁
  change g i * f i = 1 at h₂
  simp [v, h₁, h₂]

def equiv : Germ ω Aˣ ≃* (Germ ω A)ˣ :=
  MulEquiv.ofBijective (unitsToGerm ω) ⟨injective ω, surjective ω⟩

end Papers.LowTotalDegree.BCSHalting.AlgebraicGermUnits
