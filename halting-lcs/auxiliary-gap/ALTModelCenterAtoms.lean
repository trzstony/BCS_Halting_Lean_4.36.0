import Papers.LowTotalDegree.BCSHalting.ALTRankAlgebraData
import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationActual
import Papers.LowTotalDegree.BCSHalting.CenterRankClassCoordinateAlgebra
import Papers.LowTotalDegree.BCSHalting.CenterMarkovNormalized
import NormalizedCenterWalk

/-! The exact center of the literal completed tuple commutant, starting
from the genuine ALT rank-data model. The atoms are transported block
identities, not additional assumed projections or abstract weights. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.AuxiliaryGap.ALTModelCenterAtoms

open Papers.LowTotalDegree.BCSHalting
open TracialMatrixQuotient CenterSignRounding
open CenterRankClassCoordinateAlgebra
open scoped Matrix BigOperators Kronecker Matrix.Norms.Frobenius

noncomputable section

variable {S : Type} (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (U : S → ALTTracialTransition.Units dim)

def tupleUnit (s : S) : RingQuotient dim Ω :=
  q dim Ω (unitaryMatrix dim (U s))

/-- The commutant of the actual images of the given finite tuple, without
requiring a spectral or coordinate model in its definition. -/
def tupleCommutant : Subring (RingQuotient dim Ω) :=
  Subring.centralizer (Set.range (tupleUnit dim Ω U))

theorem mem_tupleCommutant (x : RingQuotient dim Ω) :
    x ∈ tupleCommutant dim Ω U ↔ ∀ s, Commute (tupleUnit dim Ω U s) x := by
  rw [tupleCommutant, Subring.mem_centralizer_iff]
  exact ⟨fun h s => h _ (Set.mem_range_self s),
    fun h _ ⟨s,hs⟩ => hs ▸ (h s).eq⟩

variable (D : ∀ i, ALTRankAlgebraData.Data (d := Fin (dim i)))

local instance rankLabelFintype (i : ℕ) : Fintype (D i).J := (D i).fintype
local instance rankLabelDecEq (i : ℕ) : DecidableEq (D i).J := (D i).decEq

/-- Definitionally the same model predicate as the prior
`PrecisionCoordinateReconstruction.RankDataModels`. -/
abbrev Model : Prop :=
  CenterRankExpectationActual.Model dim Ω (fun i => (D i).size)
    (fun i => (D i).mult) (fun i => (D i).transport) U

theorem internal_of_model (hD : Model dim Ω U D) :
    CenterRankClassInternal.HasInternalRankModel dim (fun i => (D i).size)
      (fun i => (D i).mult) (fun i => (D i).transport) Ω
      (tupleCommutant dim Ω U) := by
  intro x
  rw [mem_tupleCommutant]
  exact hD x

/-- The actual coordinate scalar projections transported to the
unchanged original matrix working coordinates. -/
def rankAtoms (i : ℕ) : Atoms (D i).J (Fin (dim i)) :=
  CenterRankClassInternal.A dim (fun k => (D k).size) (fun k => (D k).mult)
    (fun k => (D k).transport) i

theorem atom_mem_rankAlgebra (i : ℕ) (j : (D i).J) :
    (rankAtoms dim D i).p j ∈ (D i).algebra :=
  CenterRankClassAlgebra.atoms_mem (D i).size (D i).mult (D i).transport j

/-- Every ALT class has positive factor size and multiplicity. In its
actual block identity there is a diagonal entry equal to one. -/
theorem atom_ne_zero (i : ℕ) (j : (D i).J) : (rankAtoms dim D i).p j ≠ 0 := by
  let a : Fin ((D i).size j) := ⟨0, Nat.pos_of_ne_zero ((D i).size_pos j).ne⟩
  let b : Fin ((D i).mult j) := ⟨0, Nat.pos_of_ne_zero ((D i).mult_pos j).ne⟩
  let z : Σ k : (D i).J, Fin ((D i).size k) × Fin ((D i).mult k) := ⟨j, a,b⟩
  let e := (CenterBlockAtoms.atoms (D i).size (D i).mult).p j
  have he : e z z = 1 := by
    change CenterBlockTwirl.embed (D i).size (D i).mult (CenterBlockAtoms.bits (D i).size j) z z = 1
    rw [CenterBlockTwirl.embed_apply]
    simp [z, CenterBlockAtoms.bits, CenterBlockTwirl.amplify]
  intro h
  change (D i).transport e = 0 at h
  have hzero := (D i).transport.injective (h.trans (map_zero _).symm)
  exact one_ne_zero (he.symm.trans (congrArg (fun X => X z z) hzero))

theorem atom_weight_pos (i : ℕ) (j : (D i).J) :
    0 < weight (rankAtoms dim D i) j := by
  apply lt_of_le_of_ne (weight_nonneg _ _)
  exact fun h => atom_ne_zero dim D i j (weight_zero_p _ _ h.symm)

theorem atom_mass_pos (hDim : ∀ i, 0 < dim i) (i : ℕ) (j : (D i).J) :
    0 < CenterMarkovNormalized.μ (rankAtoms dim D i) j :=
  div_pos (atom_weight_pos dim D i j) (by simpa using (show 0 < (dim i : ℝ) by exact_mod_cast hDim i))

theorem atom_mass_sum (hDim : ∀ i, 0 < dim i) (i : ℕ) :
    ∑ j, CenterMarkovNormalized.μ (rankAtoms dim D i) j = 1 := by
  let _ : Nonempty (Fin (dim i)) := ⟨⟨0,hDim i⟩⟩
  exact CenterMarkovNormalized.μ_sum _

/-- The coordinate centers are the subalgebras of complex scalar
functions on the actual rank labels. -/
def coordinateCenter (i : ℕ) : Subalgebra ℂ (M dim i) :=
  coordinateAlgebra (rankAtoms dim D i)

theorem coordinateCenter_commute (i : ℕ) {x y : M dim i}
    (hx : x ∈ coordinateCenter dim D i) (hy : y ∈ coordinateCenter dim D i) :
    Commute x y :=
  coordinate_commute (rankAtoms dim D i) hx hy

theorem coordinateCenter_star (i : ℕ) {x : M dim i}
    (hx : x ∈ coordinateCenter dim D i) : star x ∈ coordinateCenter dim D i :=
  coordinate_star (rankAtoms dim D i) hx

/-- The whole complex center of the literal tuple commutant consists
exactly of the bounded internal sequences in the coordinate centers. -/
theorem center_iff_internal (hD : Model dim Ω U D) (x : RingQuotient dim Ω) :
    x ∈ LocalCenterNormalizer.centerIn (tupleCommutant dim Ω U) ↔
      ∃ Y : BSeq dim, (∀ i, Y.val i ∈ coordinateCenter dim D i) ∧
        q dim Ω Y = x := by
  let (i : ℕ) (j : (D i).J) : NeZero ((D i).size j) := (D i).size_pos j
  exact CenterRankClassCoordinateAlgebra.center_iff_internal dim
    (fun i => (D i).size) (fun i => (D i).mult) (fun i => (D i).transport) Ω
    (tupleCommutant dim Ω U) (internal_of_model dim Ω U D hD) x

theorem formAlg_mul_atom (i : ℕ) (f : (D i).J → ℂ) (j : (D i).J) :
    formAlg (rankAtoms dim D i) f * (rankAtoms dim D i).p j =
      f j • (rankAtoms dim D i).p j := by
  change (∑ k, f k • (rankAtoms dim D i).p k) * (rankAtoms dim D i).p j = _
  rw [Matrix.sum_mul]
  simp only [smul_mul_assoc]
  rw [Finset.sum_eq_single j]
  · rw [p_sq]
  · intro k _ hk
    rw [(rankAtoms dim D i).mul, ite_eq_right hk, smul_zero]
  · simp

/-- The coefficients can be chosen uniformly bounded, with the same
bound as left multiplication by the representing sequence. Test each
coefficient against its nonzero atom to eliminate its matrix norm. -/
theorem bounded_center_coefficients (hD : Model dim Ω U D) (x : RingQuotient dim Ω)
    (hx : x ∈ LocalCenterNormalizer.centerIn (tupleCommutant dim Ω U)) :
    ∃ (Y : BSeq dim) (f : ∀ i, (D i).J → ℂ) (K : ℝ), 0 ≤ K ∧ q dim Ω Y = x ∧
      (∀ i, Y.val i = formAlg (rankAtoms dim D i) (f i)) ∧ ∀ i j, ‖f i j‖ ≤ K := by
  obtain ⟨Y,hY,hq⟩ := (center_iff_internal dim Ω U D hD x).mp hx
  have hcoef (i : ℕ) : ∃ f : (D i).J → ℂ, formAlg (rankAtoms dim D i) f = Y.val i := hY i
  choose f hf using hcoef
  obtain ⟨K,hK,hBound⟩ := Y.property
  refine ⟨Y,f,K,hK,hq,fun i => (hf i).symm,?_⟩
  intro i j
  have h := (hBound i ((rankAtoms dim D i).p j)).1
  rw [← hf i, formAlg_mul_atom, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr (atom_ne_zero dim D i j))

theorem formAlg_star (i : ℕ) (f : (D i).J → ℂ) :
    (formAlg (rankAtoms dim D i) f)ᴴ = formAlg (rankAtoms dim D i) (star f) := by
  change (∑ j, f j • (rankAtoms dim D i).p j)ᴴ = ∑ j, star (f j) • (rankAtoms dim D i).p j
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, ((rankAtoms dim D i).hermitian _).eq]

theorem formAlg_norm_sq (i : ℕ) (f : (D i).J → ℂ) :
    ‖formAlg (rankAtoms dim D i) f‖ ^ 2 =
      ∑ j, weight (rankAtoms dim D i) j * ‖f j‖ ^ 2 := by
  rw [PolarCornerError.norm_sq_gram, formAlg_star dim D, ← map_mul]
  have he : star f * f = fun j => (↑(‖f j‖ ^ 2) : ℂ) := by
    funext j
    change star (f j) * f j = _
    simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.conj_mul' (f j)
  rw [he]
  exact trace_form (rankAtoms dim D i) fun j => ‖f j‖ ^ 2

/-- The finite weighted center norm is exactly the original normalized
Frobenius norm. Thus no equal-weight or minimum-atom-size hypothesis is
needed when passing to the walk. -/
theorem formAlg_normalized_norm_sq (i : ℕ) (f : (D i).J → ℂ) :
    norm₂ dim i (formAlg (rankAtoms dim D i) f) ^ 2 =
      WeightedInvariant.massSq (CenterMarkovNormalized.μ (rankAtoms dim D i)) f := by
  rw [norm₂, div_pow, Real.sq_sqrt (by positivity), formAlg_norm_sq,
    WeightedInvariant.massSq, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by
    unfold CenterMarkovNormalized.μ
    rw [Fintype.card_fin]
    ring

/-- The scalar form of the rank model and the scalar form already used
by the actual reversible walk are the same matrix. -/
theorem formAlg_eq_formComplex (i : ℕ) (f : (D i).J → ℂ) :
    formAlg (rankAtoms dim D i) f = HaltingLCS.CenterWalk.formComplex (rankAtoms dim D i) f := by
  change (∑ j, f j • (rankAtoms dim D i).p j) =
    form (rankAtoms dim D i) (fun j => (f j).re) +
      Complex.I • form (rankAtoms dim D i) (fun j => (f j).im)
  simp only [form, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun z : ℂ => z • (rankAtoms dim D i).p j) ?_
  simpa only [mul_comm] using (Complex.re_add_im (f j)).symm

/-- Uniformly bounded complex coefficients give a bounded operator
sequence in the unchanged matrix coordinates. The bound is obtained
from the validated real center contractions on real and imaginary
parts, with no lower bound on the individual atom masses. -/
def ofComplexCoefficients (f : ∀ i, (D i).J → ℂ) (K : ℝ)
    (hf : ∀ i j, ‖f i j‖ ≤ K) : BSeq dim := by
  let C := max 1 K
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKC (i : ℕ) (j : (D i).J) : ‖f i j‖ ≤ C := (hf i j).trans (le_max_right _ _)
  let R := TracialCenterSpectralCovariance.ofCoefficients dim (rankAtoms dim D)
    (fun i j => (f i j).re / C) (fun i j => by
      rw [abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
      exact (Complex.abs_re_le_norm _).trans (hKC i j))
  let V := TracialCenterSpectralCovariance.ofCoefficients dim (rankAtoms dim D)
    (fun i j => (f i j).im / C) (fun i j => by
      rw [abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
      exact (Complex.abs_im_le_norm _).trans (hKC i j))
  let W : BSeq dim := (C : ℂ) • R + ((C : ℂ) * Complex.I) • V
  have hW (i : ℕ) : W.val i = formAlg (rankAtoms dim D i) (f i) := by
    have hcoef (z : ℂ) :
        (C : ℂ) * ((z.re / C : ℝ) : ℂ) + ((C : ℂ) * Complex.I) * ((z.im / C : ℝ) : ℂ) = z := by
      have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
      push_cast
      calc
        _ = (z.re : ℂ) + Complex.I * z.im := by field_simp
        _ = z := by simpa only [mul_comm] using Complex.re_add_im z
    change (C : ℂ) • form (rankAtoms dim D i) (fun j => (f i j).re / C) +
      ((C : ℂ) * Complex.I) • form (rankAtoms dim D i) (fun j => (f i j).im / C) =
      ∑ j, f i j • (rankAtoms dim D i).p j
    simp only [form, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun z : ℂ => z • (rankAtoms dim D i).p j) (hcoef _)
  exact ⟨fun i => formAlg (rankAtoms dim D i) (f i), (funext hW) ▸ W.property⟩

@[simp] theorem ofComplexCoefficients_val (f : ∀ i, (D i).J → ℂ) (K : ℝ)
    (hf : ∀ i j, ‖f i j‖ ≤ K) (i : ℕ) :
    (ofComplexCoefficients dim D f K hf).val i = formAlg (rankAtoms dim D i) (f i) := rfl

theorem ofComplexCoefficients_mem_center (hD : Model dim Ω U D)
    (f : ∀ i, (D i).J → ℂ) (K : ℝ) (hf : ∀ i j, ‖f i j‖ ≤ K) :
    q dim Ω (ofComplexCoefficients dim D f K hf) ∈
      LocalCenterNormalizer.centerIn (tupleCommutant dim Ω U) :=
  (center_iff_internal dim Ω U D hD _).2
    ⟨ofComplexCoefficients dim D f K hf, fun i => ⟨f i,rfl⟩, rfl⟩

end

end HaltingLCS.AuxiliaryGap.ALTModelCenterAtoms
