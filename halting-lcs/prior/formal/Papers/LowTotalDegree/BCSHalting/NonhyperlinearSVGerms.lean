module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVAlgebra
public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearPresentedRows
public import Papers.LowTotalDegree.BCSHalting.TracialQuotientAction
public import Papers.LowTotalDegree.BCSHalting.TracialHilbertCore
import Mathlib.Tactic

/-! Vanishing rejection products in the exact tracial matrix ring of a
metric-ultraproduct homomorphism. Any separation of J supplies arbitrarily
good finite representatives while the signed state keeps positive norm. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVGerms

open _root_.Filter Topology TracialMatrixQuotient TracialQuotientAction
open NonhyperlinearWireGroup NonhyperlinearPresentedRows NumericWireCode VerifierWireFormat
open NonhyperlinearSVAlgebra
open scoped Matrix.Norms.Frobenius

variable {ι G : Type} [Group G] (ω : Filter ι) (dim : ι → ℕ)

abbrev UQ := TracialUnitaryQuotient.GroupQuotient ω dim
abbrev RQ := RingQuotient dim ω

def representative (φ : G →* UQ ω dim) (g : G) :
    TracialUnitaryQuotient.Seqs dim :=
  Classical.choose (QuotientGroup.mk_surjective (φ g))

theorem representative_eq (φ : G →* UQ ω dim) (g : G) :
    TracialUnitaryQuotient.q ω dim (representative ω dim φ g) = φ g :=
  Classical.choose_spec (QuotientGroup.mk_surjective (φ g))

def matrixRep (φ : G →* UQ ω dim) (g : G) : BSeq dim :=
  unitaryMatrix dim (representative ω dim φ g)

def image (φ : G →* UQ ω dim) : G →* RQ ω dim :=
  (Units.coeHom (RQ ω dim)).comp ((embedUnits dim ω).comp φ)

theorem matrixRep_image (φ : G →* UQ ω dim) (g : G) :
    q dim ω (matrixRep ω dim φ g) = image ω dim φ g := by
  unfold image
  change q dim ω (matrixRep ω dim φ g) = (embedUnits dim ω (φ g)).val
  rw [← representative_eq ω dim φ g, embedUnits_mk]
  rfl

def signedMatrix (φ : G →* UQ ω dim) (j : G) : BSeq dim :=
  1 - matrixRep ω dim φ j

theorem signedMatrix_not_null (φ : G →* UQ ω dim) (j : G) (hj : φ j ≠ 1) :
    ¬ Null dim ω (signedMatrix ω dim φ j) := by
  intro hn
  have he : q dim ω (signedMatrix ω dim φ j) = q dim ω 0 := by
    apply (q_eq_iff dim ω _ _).2
    simpa only [Subring.coe_zero, Pi.zero_apply, sub_zero, Null] using hn
  rw [signedMatrix, (q dim ω).map_sub, (q dim ω).map_zero, (q dim ω).map_one,
    matrixRep_image, sub_eq_zero] at he
  have hVal : (embedUnits dim ω (φ j)).val = (1 : (RQ ω dim)ˣ).val := he.symm
  have he' : embedUnits dim ω (φ j) = 1 := Units.ext hVal
  apply hj
  apply embedUnits_injective dim ω
  rw [map_one]
  exact he'

theorem frequently_large_of_not_null {A : BSeq dim} (h : ¬ Null dim ω A) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ i in ω, δ ≤ norm₂ dim i (A.val i) := by
  by_contra! hn
  apply h
  apply tendsto_order.2
  constructor
  · intro d hd
    exact Filter.Eventually.of_forall fun i => hd.trans_le (norm₂_nonneg dim i _)
  · intro d hd
    simpa only [Filter.Frequently, not_not] using hn d hd

theorem signedMatrix_frequently_large (φ : G →* UQ ω dim) (j : G) (hj : φ j ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ i in ω, δ ≤ norm₂ dim i ((signedMatrix ω dim φ j).val i) :=
  frequently_large_of_not_null ω dim (signedMatrix_not_null ω dim φ j hj)

def reverseRow {A : Type} [Ring A] (X : Fin 3 → A) (a : Bool × Bool × Bool) : A :=
  (bit (X 2) a.2.2 * bit (X 1) a.2.1) * bit (X 0) a.1

theorem reverseRow_eq {A : Type} [Ring A] (X : Fin 3 → A)
    (h : ∀ i j, Commute (X i) (X j)) (a : Bool × Bool × Bool) :
    reverseRow X a = rowOp X a := by
  have h₂ := bit_commute (h 2 1) a.2.2 a.2.1
  have h₀ := (bit_commute (h 2 0) a.2.2 a.1).mul_left (bit_commute (h 1 0) a.2.1 a.1)
  change (bit (X 2) a.2.2 * bit (X 1) a.2.1) * bit (X 0) a.1 =
    bit (X 0) a.1 * (bit (X 1) a.2.1 * bit (X 2) a.2.2)
  rw [h₀.eq, h₂.eq]

private theorem q_bit (X : BSeq dim) (a : Bool) :
    q dim ω (bit X a) = bit (q dim ω X) a := by
  cases a <;> simp [bit, (q dim ω).map_sub, (q dim ω).map_add, (q dim ω).map_one]

variable {L : List RowCode}

def rowRep (φ : SolutionGroup L →* UQ ω dim) (r : RowCode) (a : Bool × Bool × Bool) :
    BSeq dim :=
  reverseRow (fun i => matrixRep ω dim φ (rowValue L r i)) a

def varRep (φ : SolutionGroup L →* UQ ω dim) (r : RowCode) (i : Fin 3) (b : Bool) :
    BSeq dim :=
  bit (matrixRep ω dim φ (rowValue L r i)) b

theorem rejected_is_null (φ : SolutionGroup L →* UQ ω dim) (r : RowCode) (hr : r ∈ L)
    (i : Fin 3) (a : Bool × Bool × Bool) (b : Bool)
    (hbad : parity a ≠ r.2.2.2.1 ∨ slotBit a i ≠ b) :
    Null dim ω (rowRep ω dim φ r a * signedMatrix ω dim φ (marked L) * varRep ω dim φ r i b) := by
  let X (i : Fin 3) := image ω dim φ (rowValue L r i)
  let J₀ := image ω dim φ (marked L)
  have hSq (i : Fin 3) : X i * X i = 1 := by
    change image ω dim φ _ * image ω dim φ _ = 1
    rw [← (image ω dim φ).map_mul, rowValue_square hr, (image ω dim φ).map_one]
  have hJ : J₀ * J₀ = 1 := by
    change image ω dim φ _ * image ω dim φ _ = 1
    rw [← (image ω dim φ).map_mul, marked_square, (image ω dim φ).map_one]
  have hc (i j : Fin 3) : Commute (X i) (X j) :=
    (rowValue_commute hr i j).map (image ω dim φ)
  have hz (i : Fin 3) : Commute J₀ (X i) :=
    (marked_commute_slot hr i).map (image ω dim φ)
  have hp : X 0 * (X 1 * X 2) = if r.2.2.2.1 then J₀ else 1 := by
    change image ω dim φ _ * (image ω dim φ _ * image ω dim φ _) = _
    rw [← (image ω dim φ).map_mul, ← (image ω dim φ).map_mul, rowValue_prod hr]
    cases r.2.2.2.1 <;> simp [J₀]
  let A := rowRep ω dim φ r a * signedMatrix ω dim φ (marked L) * varRep ω dim φ r i b
  have he : q dim ω A = 0 := by
    have hRow : q dim ω (rowRep ω dim φ r a) = rowOp X a := by
      simp only [rowRep, reverseRow, (q dim ω).map_mul, q_bit, matrixRep_image]
      exact reverseRow_eq X hc a
    change q dim ω (rowRep ω dim φ r a * signedMatrix ω dim φ (marked L) *
      varRep ω dim φ r i b) = 0
    simp only [(q dim ω).map_mul, hRow, signedMatrix, (q dim ω).map_sub, (q dim ω).map_one,
      matrixRep_image, varRep, q_bit]
    rcases hbad with hpbad | hibad
    · rw [marked_parity (S := ℂ) X J₀ hJ hSq hc _ hp a hpbad, zero_mul]
    · exact marked_mismatch X J₀ hz hSq hc a i b hibad
  have hh := (q_eq_iff dim ω A 0).mp (he.trans ((q dim ω).map_zero).symm)
  simpa only [Null, Subring.coe_zero, Pi.zero_apply, sub_zero, A] using hh

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVGerms
