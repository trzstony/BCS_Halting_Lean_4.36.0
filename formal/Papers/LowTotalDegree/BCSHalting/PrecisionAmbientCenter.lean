module

public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceGaps
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
import Mathlib.Tactic

/-! Actual central-column elements are central signs of the exact H
commutant. The top diagonal action preserves that commutant and its
center, without assuming a finite-dimensional model of either one. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionAmbientCenter

open Turing Filter MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch
open MatrixSOSKazhdanInputs PrecisionCanonicalWords PrecisionConjugationTests
open PrecisionCountersequenceAction PrecisionCountersequenceGaps PrecisionCountersequence
open TracialQuotientAction TracialActionGeometry
open FiniteMatrixSpecialization HaltingGroupWitness MatrixGroupWords
open scoped Topology

theorem cEntry_commutes_h (n : ℕ) (i : Fin (n + 3)) (a : A)
    (g : G n) (hg : g ∈ hGenerated n) : Commute (cEntry n i a) g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨s, rfl⟩ := hg
    have rootComm {u v : Index n} (huv : u ≠ v) (hlu : last n ≠ u)
        (hvi : v ≠ top n i) (b : A) :
        Commute (cEntry n i a) (transvectionUnit u v huv b) :=
      congrArg Subtype.val <| CorrectedCodeMatrixAction.root_commute
        (top n i) (last n) u v (top_ne_last n i) huv hlu hvi a b
    rcases s with ⟨p, c⟩ | ⟨j, m⟩ | j
    · exact rootComm ((middle n).injective.ne p.property) (middle_ne_last n _).symm
        (top_ne_middle n _ _).symm _
    · exact rootComm (top_ne_middle n j m) (top_ne_last n j).symm
        (top_ne_middle n i m).symm _
    · exact rootComm (middle_ne_last n j) (middle_ne_last n j).symm (top_ne_last n i).symm _
  | one => exact Commute.one_right _
  | mul _ _ _ _ hx hy => exact hx.mul_right hy
  | inv _ _ hx => exact hx.inv_right

theorem cEntry_add (n : ℕ) (i : Fin (n + 3)) (a b : A) :
    cEntry n i (a + b) = cEntry n i a * cEntry n i b :=
  (transvectionUnit_mul (top_ne_last n i) a b).symm

theorem cEntry_sq (n : ℕ) (i : Fin (n + 3)) (a : A) :
    cEntry n i a * cEntry n i a = 1 := by
  rw [← cEntry_add, CharTwo.add_self_eq_zero]
  exact transvectionUnit_zero (top_ne_last n i)

theorem cEntry_conj (n : ℕ) (i j k : Fin (n + 3)) (hij : i ≠ j)
    (s a : A) :
    let t := transvectionUnit (top n i) (top n j) ((top n).injective.ne hij) s
    t * cEntry n k a * t⁻¹ =
      if j = k then cEntry n k a * cEntry n i (s * a) else cEntry n k a := by
  dsimp only
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    let t := transvectionUnit (top n i) (top n j) ((top n).injective.ne hij) s
    have hc : t * cEntry n j a * t⁻¹ * (cEntry n j a)⁻¹ = cEntry n i (s * a) :=
      transvection_comm ((top n).injective.ne hij) (top_ne_last n j) (top_ne_last n i) s a
    have he := congrArg (· * cEntry n j a) hc
    rw [mul_assoc _ (cEntry n j a)⁻¹, inv_mul_cancel, mul_one] at he
    exact he.trans (cEntry_commutes_h n i _ _ (c_mem n j a)).eq
  · rw [ite_eq_right h]
    let t := transvectionUnit (top n i) (top n j) ((top n).injective.ne hij) s
    have hc : Commute t (cEntry n k a) :=
      congrArg Subtype.val <| CorrectedCodeMatrixAction.root_commute
        (top n i) (top n j) (top n k) (last n) ((top n).injective.ne hij) (top_ne_last n k)
        ((top n).injective.ne h) (top_ne_last n i).symm s a
    change t * cEntry n k a * t⁻¹ = _
    rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

section Algebra

variable {R : Type} [Ring R]

abbrev HGroup (n : ℕ) := group n (hLabel n)
abbrev PGroup (n : ℕ) := group n (pLabel n)

theorem subgroup_le_generated {I : Type} {n : ℕ} (label : I → Letter n) :
    group n label ≤ Generated n := by
  apply (Subgroup.closure_le _).2
  rintro _ ⟨s, rfl⟩
  exact Subgroup.subset_closure ⟨label s, rfl⟩

def hIncl (n : ℕ) : HGroup n →* Generated n :=
  Subgroup.inclusion (subgroup_le_generated (hLabel n))

def pIncl (n : ℕ) : PGroup n →* Generated n :=
  Subgroup.inclusion (subgroup_le_generated (pLabel n))

def hCentral (n : ℕ) (i : Fin (n + 3)) (a : A) : HGroup n :=
  ⟨cEntry n i a, c_mem n i a⟩

def hCommutant {n : ℕ} (φ : Generated n →* Rˣ) : Subring R :=
  Subring.centralizer (Set.range fun g : HGroup n => (φ (hIncl n g)).val)

theorem mem_hCommutant {n : ℕ} (φ : Generated n →* Rˣ) (x : R) :
    x ∈ hCommutant φ ↔ ∀ g : HGroup n, inner (φ (hIncl n g)) x = x := by
  constructor
  · intro hx g
    apply (inner_fixed_iff_commute _ _).2
    exact (Subring.mem_centralizer_iff.mp hx) _ ⟨g, rfl⟩
  · intro hx
    apply Subring.mem_centralizer_iff.mpr
    rintro _ ⟨g, rfl⟩
    exact (inner_fixed_iff_commute _ _).1 (hx g)

theorem hCentral_mem_commutant {n : ℕ} (φ : Generated n →* Rˣ) (i : Fin (n + 3)) (a : A) :
    (φ (hIncl n (hCentral n i a))).val ∈ hCommutant φ := by
  apply Subring.mem_centralizer_iff.mpr
  rintro _ ⟨g, rfl⟩
  have he : Commute (hIncl n g) (hIncl n (hCentral n i a)) := by
    apply Subtype.ext
    exact (cEntry_commutes_h n i a g.val g.property).symm
  exact congrArg Units.val (he.map φ).eq

def commutantCentral {n : ℕ} (φ : Generated n →* Rˣ) (i : Fin (n + 3)) (a : A) :
    hCommutant φ := ⟨_, hCentral_mem_commutant φ i a⟩

theorem hCentral_mem_center {n : ℕ} (φ : Generated n →* Rˣ) (i : Fin (n + 3)) (a : A) :
    commutantCentral φ i a ∈ Subring.center (hCommutant φ) := by
  apply Subring.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  exact ((Subring.mem_centralizer_iff.mp x.property) _ ⟨hCentral n i a, rfl⟩).symm

def conjH {n : ℕ} (p : PGroup n) (g : HGroup n) : HGroup n :=
  ⟨p.val * g.val * p.val⁻¹, p_conjugates_h n p.property g.property⟩

theorem p_conj_normalizes_commutant {n : ℕ} (φ : Generated n →* Rˣ)
    (p : PGroup n) {x : R} (hx : x ∈ hCommutant φ) :
    inner (φ (pIncl n p)) x ∈ hCommutant φ := by
  let D := innerHom.comp φ
  apply (mem_hCommutant φ _).2
  intro g
  have hg := (mem_hCommutant φ x).1 hx (conjH p⁻¹ g)
  change D (hIncl n g) (D (pIncl n p) x) = D (pIncl n p) x
  change D (hIncl n (conjH p⁻¹ g)) x = x at hg
  rw [← RingAut.mul_apply, ← map_mul]
  have he : hIncl n g * pIncl n p = pIncl n p * hIncl n (conjH p⁻¹ g) := by
    apply Subtype.ext
    change g.val * p.val = p.val * (p.val⁻¹ * g.val * p.val⁻¹⁻¹)
    group
  rw [he, map_mul, RingAut.mul_apply, hg]

def commutantConjugation {n : ℕ} (φ : Generated n →* Rˣ) (p : PGroup n) :
    RingAut (hCommutant φ) where
  toFun x := ⟨inner (φ (pIncl n p)) x.val, p_conj_normalizes_commutant φ p x.property⟩
  invFun x := ⟨inner (φ (pIncl n p⁻¹)) x.val, p_conj_normalizes_commutant φ p⁻¹ x.property⟩
  left_inv x := by
    apply Subtype.ext
    let D := innerHom.comp φ
    change D (pIncl n p⁻¹) (D (pIncl n p) x.val) = _
    rw [← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
      RingAut.one_apply]
  right_inv x := by
    apply Subtype.ext
    let D := innerHom.comp φ
    change D (pIncl n p) (D (pIncl n p⁻¹) x.val) = _
    rw [← RingAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      RingAut.one_apply]
  map_add' x y := Subtype.ext (map_add (inner (φ (pIncl n p))) x.val y.val)
  map_mul' x y := Subtype.ext (map_mul (inner (φ (pIncl n p))) x.val y.val)

theorem p_conj_normalizes_center {n : ℕ} (φ : Generated n →* Rˣ)
    (p : PGroup n) {x : hCommutant φ} (hx : x ∈ Subring.center (hCommutant φ)) :
    commutantConjugation φ p x ∈ Subring.center (hCommutant φ) := by
  apply Subring.mem_center_iff.mpr
  intro y
  obtain ⟨z, rfl⟩ := (commutantConjugation φ p).surjective y
  rw [← map_mul, ← map_mul, Subring.mem_center_iff.mp hx z]

theorem hCentral_marked (n : ℕ) :
    hIncl n (hCentral n (topThree n 0) FourRelatorCompiler.witness.polynomial) =
      wordElement n (markedWord n) := by
  apply Subtype.ext
  calc
    _ = cEntry n (topThree n 0) FourRelatorCompiler.witness.polynomial := rfl
    _ = actual n (markedWord n) := by
      rw [actual, markedWord, value_centralWord]
      rfl
    _ = (wordElement n (markedWord n)).val := (wordElement_val n _).symm

end Algebra

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M) (l : Filter ℕ)

set_option synthInstance.maxHeartbeats 240000 in
-- Resolve tracial-quotient algebra instances.
set_option maxHeartbeats 1000000 in
-- Elaborate the center subtype over the original tracial quotient.
theorem marked_central_sign [NeBot l] (hk : Tendsto (fun i => (a i).k) l atTop) :
    let φ := matrixRepresentation l a hk
    let z := commutantCentral φ (topThree (n + 1) 0) FourRelatorCompiler.witness.polynomial
    z ∈ Subring.center (hCommutant φ) ∧ z.val ≠ 1 ∧ star z.val = z.val ∧ z.val * z.val = 1 := by
  dsimp only
  let φ := matrixRepresentation l a hk
  let w := wordElement (n + 1) (markedWord (n + 1))
  have hw : w * w = 1 := by
    dsimp only [w]
    rw [← hCentral_marked]
    apply Subtype.ext
    exact cEntry_sq _ _ _
  have hu : φ w * φ w = 1 := by rw [← map_mul, hw, map_one]
  have hs : star (φ w).val = (φ w).inv :=
    embedUnits_star (fun i => (a i).dim) l (representation l a hk w)
  have hInv : (φ w)⁻¹ = φ w := (eq_inv_of_mul_eq_one_right hu).symm
  refine ⟨hCentral_mem_center _ _ _, ?_, ?_, ?_⟩
  · change (φ (hIncl _ (hCentral _ _ _))).val ≠ 1
    rw [hCentral_marked]
    intro he
    exact matrixRepresentation_mark_ne_one l a hk (Units.ext he)
  · change star (φ (hIncl _ (hCentral _ _ _))).val = (φ (hIncl _ (hCentral _ _ _))).val
    rw [hCentral_marked, hs]
    exact congrArg Units.val hInv
  · change (φ (hIncl _ (hCentral _ _ _))).val * (φ (hIncl _ (hCentral _ _ _))).val = 1
    rw [hCentral_marked]
    exact congrArg Units.val hu

set_option synthInstance.maxHeartbeats 240000 in
-- Resolve tracial-quotient algebra instances.
set_option maxHeartbeats 1000000 in
-- Compare the completed norm with the original normalized matrix distances.
theorem marked_central_distance (Ω : Ultrafilter ℕ) (hk : Tendsto (fun i => (a i).k) Ω atTop) :
    let dim := fun i => (a i).dim
    let φ := matrixRepresentation (↑Ω : Filter ℕ) a hk
    let z := commutantCentral φ (topThree (n + 1) 0) FourRelatorCompiler.witness.polynomial
    1 / 2 ≤ ‖TracialHilbertAction.coeL2 dim Ω z.val - TracialHilbertAction.coeL2 dim Ω 1‖ := by
  dsimp only
  let dim := fun i => (a i).dim
  let A₀ := fun i => value (a i).unitary (markedWord (n + 1))
  have hq : (matrixRepresentation (↑Ω : Filter ℕ) a hk
      (wordElement (n + 1) (markedWord (n + 1)))).val =
      TracialMatrixQuotient.q dim Ω (TracialMatrixQuotient.unitaryMatrix dim A₀) := by
    unfold matrixRepresentation
    rw [MonoidHom.comp_apply, representation_word, wordImage, embedUnits_mk]
    rfl
  have h1 : TracialMatrixQuotient.q dim Ω 1 = 1 := map_one _
  have ht := TracialDenseBounds.dense_dist_limit dim Ω
    (TracialMatrixQuotient.unitaryMatrix dim A₀) 1
  have he (i : ℕ) : TracialMatrixQuotient.norm₂ dim i
      ((TracialMatrixQuotient.unitaryMatrix dim A₀).val i -
        (1 : TracialMatrixQuotient.BSeq dim).val i)
      = SlofstraSixRows.hsDistance (A₀ i) 1 := by
    simp only [TracialMatrixQuotient.norm₂, SlofstraSixRows.hsDistance, Fintype.card_fin]
    rfl
  simp only [he] at ht
  have hbound := ge_of_tendsto ht (Eventually.of_forall fun i => (a i).mark)
  change (1 / 2 : ℝ) ≤ ‖TracialHilbertAction.coeL2 dim Ω
    ((matrixRepresentation (↑Ω : Filter ℕ) a hk
      (hIncl (n + 1) (hCentral (n + 1) (topThree (n + 1) 0)
        FourRelatorCompiler.witness.polynomial))).val) - TracialHilbertAction.coeL2 dim Ω 1‖
  rw [hCentral_marked, hq]
  change (1 / 2 : ℝ) ≤ ‖TracialDenseBounds.dense dim Ω (TracialMatrixQuotient.unitaryMatrix dim A₀)
    - TracialHilbertAction.coeL2 dim Ω 1‖
  rw [← h1]
  exact hbound

end Papers.LowTotalDegree.BCSHalting.PrecisionAmbientCenter
