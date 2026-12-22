module

public import Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient
import Mathlib.Tactic

/-! The algebraic tracial quotient carries the coordinatewise matrix
adjoint because the normalized Hilbert–Schmidt null ideal is star closed. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialQuotientStar

open Matrix Filter TracialMatrixQuotient

variable {ι : Type} (dim : ι → ℕ) (ω : Filter ι)

instance : StarRing (BSeq dim) where
  star A := ⟨fun i => (A.val i)ᴴ, bounded_adjoint dim A.property⟩
  star_involutive := fun A => Subtype.ext
    (funext fun i => Matrix.conjTranspose_conjTranspose (A.val i))
  star_mul := fun A B => Subtype.ext (funext fun i => Matrix.conjTranspose_mul (A.val i) (B.val i))
  star_add := fun A B => Subtype.ext (funext fun i => Matrix.conjTranspose_add (A.val i) (B.val i))

def quotientStar : RingQuotient dim ω → RingQuotient dim ω :=
  Quotient.lift (fun A : BSeq dim => q dim ω (star A)) (by
    intro A B h
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
    rw [← star_sub]
    exact null_adjoint dim ω ((Submodule.quotientRel_def _).1 h))

theorem quotientStar_q (A : BSeq dim) :
    quotientStar dim ω (q dim ω A) = q dim ω (star A) := rfl

instance : StarRing (RingQuotient dim ω) where
  star := quotientStar dim ω
  star_involutive := by
    intro a
    refine Quotient.inductionOn' a ?_
    intro A
    change q dim ω (star (star A)) = q dim ω A
    rw [star_star]
  star_mul := by
    intro a b
    induction a using Quotient.inductionOn' with
    | _ A =>
      induction b using Quotient.inductionOn' with
      | _ B =>
        change q dim ω (star (A * B)) = q dim ω (star B) * q dim ω (star A)
        rw [star_mul]
        rfl
  star_add := by
    intro a b
    induction a using Quotient.inductionOn' with
    | _ A =>
      induction b using Quotient.inductionOn' with
      | _ B =>
        change q dim ω (star (A + B)) = q dim ω (star A) + q dim ω (star B)
        rw [star_add]
        rfl

theorem star_q (A : BSeq dim) : star (q dim ω A) = q dim ω (star A) := rfl

end Papers.LowTotalDegree.BCSHalting.TracialQuotientStar
