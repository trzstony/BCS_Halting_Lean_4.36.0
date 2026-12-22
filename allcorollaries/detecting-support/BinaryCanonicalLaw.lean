import BinaryCoefficientSpaces
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! Instantiation by the least permitted field and any chosen binary
basis, including the exact zero-dimensional point mass. -/

noncomputable section

namespace HaltingLCS.DetectingSupport

open Finset

def fieldExponent (d : ℕ) : ℕ := Nat.clog 2 (2*d)

def fieldSize (d : ℕ) : ℕ := 2 ^ fieldExponent d

theorem fieldSize_ge (d : ℕ) : 2*d ≤ fieldSize d :=
  Nat.le_pow_clog (by decide : 1 < 2) _

theorem fieldSize_min (d n : ℕ) (h : 2*d ≤ 2 ^ n) : fieldSize d ≤ 2 ^ n := by
  have he : fieldExponent d ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 h
  exact Nat.pow_le_pow_right (by decide) he

theorem fieldExponent_pos {d : ℕ} (hd : 0 < d) : 0 < fieldExponent d :=
  Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < 2*d)

abbrev CanonicalField (d : ℕ) := GaloisField 2 (fieldExponent d)

instance (d : ℕ) : Fintype (CanonicalField d) := Fintype.ofFinite _

theorem canonicalField_card {d : ℕ} (hd : 0 < d) :
    Fintype.card (CanonicalField d) = fieldSize d := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ (fieldExponent_pos hd).ne']
  rfl

theorem canonical_seed_count {d : ℕ} (hd : 0 < d) :
    Fintype.card (CanonicalField d × CanonicalField d) = (fieldSize d)^2 := by
  rw [Fintype.card_prod, canonicalField_card hd, pow_two]

variable {Ω V W : Type*} [Fintype Ω]
  [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

theorem detecting_equiv (s : Ω → V) (p : ℝ) (hs : Detecting p s) (e : V ≃ₗ[ZMod 2] W) :
    Detecting p (fun z => e (s z)) := by
  intro L hL
  have hNe : L.comp e.toLinearMap ≠ 0 := by
    intro h
    apply hL
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    exact LinearMap.congr_fun h v
  exact hs _ hNe

/-- For a given basis the law sends the literal power-evaluation
coordinates back to that vector space. -/
def basisSample {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (z : CanonicalField d × CanonicalField d) : V :=
  b.equivFun.symm (sampleField d z)

theorem basisSample_detecting {d : ℕ} (hd : 0 < d) (b : Module.Basis (Fin d) (ZMod 2) V) :
    Detecting (1/4) (basisSample b) :=
  detecting_equiv _ (1/4) (field_sample_detecting d hd
    (by rw [canonicalField_card hd]; exact fieldSize_ge d)) b.equivFun.symm

/-- The manuscript's branch d = 0 really can use one seed. -/
theorem zeroSample_detecting (b : Module.Basis (Fin 0) (ZMod 2) V) (p : ℝ) :
    Detecting p (fun _ : Unit => (0 : V)) := by
  intro L hL
  exfalso
  apply hL
  apply LinearMap.ext
  intro x
  have hx : x = 0 := b.equivFun.injective (Subsingleton.elim _ _)
  rw [hx, map_zero, LinearMap.zero_apply]

/-- The actual μ₂ built from the smallest eligible field and two
independent μ₁ seeds. No surjectivity or uniformity assumption on the
product distribution is used. -/
theorem canonical_coefficient16_detecting {A : Type*} {d : ℕ} (hd : 0 < d)
    (b : Module.Basis (Fin d) (ZMod 2) (coefficients A 8)) :
    Detecting (1/16)
      (fun z : (CanonicalField d × CanonicalField d) × (CanonicalField d × CanonicalField d) =>
        coefficientProduct 8 8 (basisSample b z.1) (basisSample b z.2)) :=
  coefficient16_product_detecting _ (basisSample_detecting hd b)

end HaltingLCS.DetectingSupport
