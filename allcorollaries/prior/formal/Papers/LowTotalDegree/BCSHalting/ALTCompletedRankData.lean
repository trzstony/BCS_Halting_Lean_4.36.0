module

public import Papers.LowTotalDegree.BCSHalting.ALTRankAlgebraData
public import Papers.LowTotalDegree.BCSHalting.ALTCompletedClassExpectation

/-! The rank-model certificate with the completed physical expectation,
and its exact same/absent rectangle formulas including the remainder. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCompletedRankData

open Matrix Round ALTClassFrames ALTClassAlgebra ALTClassProjectionFrame
open ALTFullFrameTransport ALTCornerGapFrame ALTCompletedClassExpectation
open CenterRankExpectation
open scoped MatrixOrder ComplexOrder

variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
variable (n r : C → ℕ)
local notation "M" => Matrix d d ℂ

def ambientOf (A : ALTRankAlgebraData.Data (d := d)) : M →ₗ[ℂ] M :=
  letI := A.fintype
  letI := A.decEq
  ambient A.size A.mult A.transport

def Canonical (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (A : ALTRankAlgebraData.Data (d := d)) : Prop :=
  ∀ X : M, ambientOf A X =
    retained n r V X + (1 - support n r V) * X * (1 - support n r V)


def compressLinear (Q : M) : M →ₗ[ℂ] M where
  toFun X := Q * X * Q
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
@[simp] theorem compressLinear_apply (Q X : M) :
    compressLinear Q X = Q * X * Q := rfl

theorem canonical_linear_eq (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    {A : ALTRankAlgebraData.Data (d := d)} (hA : Canonical n r V A) :
    ambientOf A = retainedLinear n r V + compressLinear (1 - support n r V) := by
  apply LinearMap.ext
  intro X
  exact hA X


theorem ambient_compress_input (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) {A : ALTRankAlgebraData.Data (d := d)} (hA : Canonical n r V A)
    (X : M) :
    ambientOf A (support n r V * X * support n r V) = retained n r V X := by
  let G := support n r V
  have hG : IsProj G := by
    rw [show G = frame n r V * (frame n r V)ᴴ from (frame_cogram n r V).symm]
    exact isProj_of_isometry (frame_gram n r V hg)
  have hz : (1 - G) * G = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hG.2, sub_self]
  rw [hA _, retained_compress_input n r V hg]
  have h : (1 - G) * (G * X * G) * (1 - G) = 0 := by
    calc
      _ = ((1 - G) * G) * X * G * (1 - G) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hz, Matrix.zero_mul]
  change retained n r V X + (1 - G) * (G * X * G) * (1 - G) = _
  rw [h, add_zero]

variable [∀ c, NeZero (n c)] [∀ c, NeZero (r c)]

/-- There is no extra class when the retained frame is already full. -/
def noComplementData (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) (hc : frame n r V * (frame n r V)ᴴ = 1) :
    ALTRankAlgebraData.Data (d := d) :=
  ⟨C, inferInstance, inferInstance, n, r, inferInstance, inferInstance,
    changeFrame (frame n r V) (frame_gram n r V hg) hc⟩

theorem noComplement_canonical (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) (hc : frame n r V * (frame n r V)ᴴ = 1) :
    Canonical n r V (noComplementData n r V hg hc) := by
  intro X
  have hs : support n r V = 1 := (frame_cogram n r V).symm.trans hc
  change ambient n r (changeFrame (frame n r V) (frame_gram n r V hg) hc) X = _
  rw [← retained_eq_ambient n r V hg hc X]
  simp [hs]

/-- Exactly one extra class, of multiplicity one, for a nonzero remainder. -/
def adjoinData (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) {m : ℕ} (hm : NeZero m) (J : Matrix d (Fin m) ℂ)
    (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - support n r V) :
    ALTRankAlgebraData.Data (d := d) := by
  have hn (c : Option C) : NeZero (nFull n m c) := by
    cases c
    · exact hm
    · infer_instance
  have hMult (c : Option C) : NeZero (rFull r c) := by
    cases c <;> infer_instance
  exact ⟨Option C, inferInstance, inferInstance, nFull n m, rFull r, hn, hMult,
    transport n r (frame n r V) J (frame_gram n r V hg) hJ
      (hJc.trans (by rw [frame_cogram]))⟩

theorem adjoin_canonical (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) {m : ℕ} (hm : NeZero m) (J : Matrix d (Fin m) ℂ)
    (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - support n r V) :
    Canonical n r V (adjoinData n r V hg hm J hJ hJc) := by
  intro X
  exact ambient_transport n r V J hg hJ hJc X

theorem exists_canonical_data (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) : ∃ A : ALTRankAlgebraData.Data (d := d), Canonical n r V A := by
  let S := support n r V
  let Q := 1 - S
  have hQ : IsProj Q := by
    rw [show Q = 1 - frame n r V * (frame n r V)ᴴ from by rw [frame_cogram]]
    exact frame_proj n r _ (frame_gram n r V hg)
  by_cases hz : Q = 0
  · have hs : S = 1 := (sub_eq_zero.mp hz).symm
    have hc : frame n r V * (frame n r V)ᴴ = 1 := (frame_cogram n r V).trans hs
    exact ⟨noComplementData n r V hg hc, noComplement_canonical n r V hg hc⟩
  · have hrank := ALTAssemblyRankLoss.rank_nonzero_of_proj_ne_zero Q hQ hz
    obtain ⟨J, hJ, hJc⟩ := exists_rank_frame Q hQ
    exact ⟨adjoinData n r V hg hrank J hJ hJc, adjoin_canonical n r V hg hrank J hJ hJc⟩

omit [∀ c, NeZero (n c)] [∀ c, NeZero (r c)] in
theorem same_rectangle {K : Type} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    {A : ALTRankAlgebraData.Data (d := d)} (hA : Canonical n r V A)
    (P : K → M) (hH : ∀ i, (P i)ᴴ = P i) (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (place : Slot n → K) (hp : Function.Injective place)
    (hV : ∀ c j, P (place ⟨c, j⟩) * V c j = V c j)
    (a : UIndex n) (X : M)
    (hXL : P (place ⟨a.1, a.2.1⟩) * X = X) (hXR : X * P (place ⟨a.1, a.2.2⟩) = X) :
    ambientOf A X =
      (((unitAt n r V a)ᴴ * X).trace / (r a.1 : ℂ)) • unitAt n r V a +
        (1 - support n r V) * X * (1 - support n r V) := by
  rw [hA X, retained_same_rectangle n r V P hH hP place hp hV a X hXL hXR]

omit [∀ c, NeZero (n c)] [∀ c, NeZero (r c)] in
theorem missing_rectangle {K : Type} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    {A : ALTRankAlgebraData.Data (d := d)} (hA : Canonical n r V A)
    (P : K → M) (hH : ∀ i, (P i)ᴴ = P i) (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (place : Slot n → K) (hV : ∀ c j, P (place ⟨c, j⟩) * V c j = V c j)
    (i j : K)
    (hMissing : ∀ a : UIndex n, (i, j) ≠ (place ⟨a.1, a.2.1⟩, place ⟨a.1, a.2.2⟩))
    (X : M) (hXL : P i * X = X) (hXR : X * P j = X) :
    ambientOf A X = (1 - support n r V) * X * (1 - support n r V) := by
  rw [hA X, retained_missing_rectangle n r V P hH hP place hV i j hMissing X hXL hXR, zero_add]


omit [∀ c, NeZero (n c)] [∀ c, NeZero (r c)] in
theorem ambient_eq_retained_of_left_remainder_zero
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    {A : ALTRankAlgebraData.Data (d := d)} (hA : Canonical n r V A)
    (X : M) (hX : (1 - support n r V) * X = 0) :
    ambientOf A X = retained n r V X := by
  rw [hA X, hX, Matrix.zero_mul, add_zero]

omit [∀ c, NeZero (n c)] [∀ c, NeZero (r c)] in
theorem ambient_eq_retained_of_right_remainder_zero
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    {A : ALTRankAlgebraData.Data (d := d)} (hA : Canonical n r V A)
    (X : M) (hX : X * (1 - support n r V) = 0) :
    ambientOf A X = retained n r V X := by
  rw [hA X, Matrix.mul_assoc, hX, Matrix.mul_zero, add_zero]

end Papers.LowTotalDegree.BCSHalting.ALTCompletedRankData
