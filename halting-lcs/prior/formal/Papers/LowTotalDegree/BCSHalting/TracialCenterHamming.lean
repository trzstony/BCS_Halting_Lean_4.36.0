module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterCodeSeparation
public import Papers.LowTotalDegree.BCSHalting.TracialMajorityWeakMass
import Mathlib.Tactic

/-! Exact Hamming distance for the subgroup of internal tracial signs:
it is the mass of the negative event of their product. The triangle
inequality follows from nonnegativity of the intersection of the two
commuting disagreement events. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterHamming

open Filter CenterSignRounding TracialHilbertAction TracialLimitFunctional TracialSignIndicators
open TracialCenterInvariantL2 TracialCenterCodeSeparation TracialMajorityWeakMass

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "el" => signElement dim Ω Z

def hamming (a b : Signs dim Ω Z) : ℝ := mass dim Ω (negative dim Ω (el (a * b)))

theorem hamming_nonneg (a b : Signs dim Ω Z) : 0 ≤ hamming dim Ω Z a b :=
  mass_nonneg dim Ω (negative_sign_event dim Ω Z (a * b))

theorem hamming_comm (a b : Signs dim Ω Z) : hamming dim Ω Z a b = hamming dim Ω Z b a := by
  unfold hamming
  rw [mul_comm a b]

theorem negative_commute {a b : E dim Ω} (h : Commute a b) :
    Commute (negative dim Ω a) (negative dim Ω b) := by
  have h' := (Commute.one_left (1 - b)).sub_left ((Commute.one_right a).sub_right h)
  change (1 / 2 : ℂ) • (1 - a) * ((1 / 2 : ℂ) • (1 - b)) =
    (1 / 2 : ℂ) • (1 - b) * ((1 / 2 : ℂ) • (1 - a))
  simp only [smul_mul_assoc, mul_smul_comm, h'.eq]

theorem negative_mass (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) (a : E dim Ω) :
    mass dim Ω (negative dim Ω a) = (1 - mass dim Ω a) / 2 := by
  unfold negative mass
  rw [TracialHilbertCore.trace_smul]
  have hSub (x y : E dim Ω) :
      traceFun dim Ω (x - y) = traceFun dim Ω x - traceFun dim Ω y :=
    (TracialHilbertCore.traceLinear dim Ω).map_sub x y
  have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hSub, trace_one dim Ω hd, hHalf, Complex.mul_re,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

theorem hamming_triangle (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (a b c : Signs dim Ω Z) :
    hamming dim Ω Z a c ≤ hamming dim Ω Z a b + hamming dim Ω Z b c := by
  let x := el (a * b)
  let y := el (b * c)
  have hxy : Commute x y := by
    change el (a * b) * el (b * c) = el (b * c) * el (a * b)
    rw [← signElement_mul, ← signElement_mul, mul_comm (a * b) (b * c)]
  have hb : b * b = 1 := Subtype.ext
    (TracialCenterSignModule.sign_square dim (Ω : Filter ℕ) Z b.property)
  have hProd : x * y = el (a * c) := by
    change el (a * b) * el (b * c) = _
    rw [← signElement_mul, mul_assoc a b (b * c), ← mul_assoc b b c, hb, one_mul]
  have hJoint := negative_joint dim Ω x y hd
  have hPos : 0 ≤ joint dim Ω (negative dim Ω x) (negative dim Ω y) :=
    mass_nonneg dim Ω (event_mul dim Ω
      (negative_sign_event dim Ω Z (a * b)) (negative_sign_event dim Ω Z (b * c))
      (negative_commute dim Ω hxy))
  rw [hProd] at hJoint
  unfold hamming
  change mass dim Ω (negative dim Ω (el (a * c))) ≤
    mass dim Ω (negative dim Ω x) + mass dim Ω (negative dim Ω y)
  linarith

end Papers.LowTotalDegree.BCSHalting.TracialCenterHamming
