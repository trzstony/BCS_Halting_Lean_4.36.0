module

public import Papers.LowTotalDegree.BCSHalting.ALTClassProjectionFrame
public import Papers.LowTotalDegree.BCSHalting.ALTClassAlgebra

/-! The conditional expectation on the retained corner, before completing
the physical frame. Its ordered physical-rectangle coefficients do not
require the retained frame to span the ambient space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCompletedClassExpectation

open Matrix Finset Cslib.Quantum
open ALTClassFrames ALTFullFrameTransport ALTClassTransportFormula
open ALTClassProjectionFrame ALTRectangleOrthogonality
open CenterRankExpectation
open scoped BigOperators

variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
variable (n r : C → ℕ)
local notation "M" => Matrix d d ℂ

def retained (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (X : M) : M :=
  frame n r V * E n r ((frame n r V)ᴴ * X * frame n r V) * (frame n r V)ᴴ


def retainedLinear (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) : M →ₗ[ℂ] M where
  toFun := retained n r V
  map_add' X Y := by
    let W := frame n r V
    change W * Elinear n r (Wᴴ * (X + Y) * W) * Wᴴ =
      W * Elinear n r (Wᴴ * X * W) * Wᴴ + W * Elinear n r (Wᴴ * Y * W) * Wᴴ
    rw [Matrix.mul_add, Matrix.add_mul, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by
    let W := frame n r V
    change W * Elinear n r (Wᴴ * (a • X) * W) * Wᴴ = a • (W * Elinear n r (Wᴴ * X * W) * Wᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq d] in
@[simp] theorem retainedLinear_apply
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (X : M) :
    retainedLinear n r V X = retained n r V X := rfl

omit [DecidableEq d] in
theorem retained_compress_input
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V) (X : M) :
    retained n r V (support n r V * X * support n r V) = retained n r V X := by
  let W := frame n r V
  have hW : Wᴴ * W = 1 := frame_gram n r V hg
  have h : Wᴴ * (support n r V * X * support n r V) * W = Wᴴ * X * W := by
    rw [← frame_cogram]
    change Wᴴ * (W * Wᴴ * X * (W * Wᴴ)) * W = Wᴴ * X * W
    calc
      _ = (Wᴴ * W) * (Wᴴ * X * W) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.one_mul, Matrix.mul_one]
  unfold retained
  exact congrArg (fun Z => W * E n r Z * Wᴴ) h

omit [DecidableEq d] in
theorem retained_compress_output
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V) (X : M) :
    support n r V * retained n r V X * support n r V = retained n r V X := by
  let W := frame n r V
  let Z := E n r (Wᴴ * X * W)
  have hW : Wᴴ * W = 1 := frame_gram n r V hg
  rw [← frame_cogram, retained]
  change W * Wᴴ * (W * Z * Wᴴ) * (W * Wᴴ) = W * Z * Wᴴ
  calc
    _ = W * (Wᴴ * W) * Z * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one, Matrix.mul_one]

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem mean_coefficient
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (X : M)
    (c : C) (i j : Fin (n c)) :
    partialMean n r ((frame n r V)ᴴ * X * frame n r V) c i j =
      (((units n r V c i j)ᴴ * X).trace / (r c : ℂ)) := by
  simp only [partialMean, Matrix.smul_apply, partialTraceRight_apply, block, submatrix_apply,
    smul_eq_mul]
  have h (k : Fin (r c)) :
      (((frame n r V)ᴴ * X * frame n r V)) ⟨c, i, k⟩ ⟨c, j, k⟩ =
        (((V c i)ᴴ * X) * V c j) k k := rfl
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  change (r c : ℂ)⁻¹ * ((((V c i)ᴴ * X) * V c j).trace) = _
  rw [Matrix.trace_mul_comm ((V c i)ᴴ * X) (V c j), units,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    div_eq_mul_inv, mul_comm]

omit [DecidableEq d] in
theorem retained_sum (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (X : M) :
    retained n r V X =
      ∑ a : UIndex n, (((unitAt n r V a)ᴴ * X).trace / (r a.1 : ℂ)) • unitAt n r V a := by
  rw [retained, E, physical_units_formula, Fintype.sum_sigma]
  refine sum_congr rfl (fun c _ => ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [mean_coefficient]
  rfl

theorem retained_eq_ambient (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) (hc : frame n r V * (frame n r V)ᴴ = 1) (X : M) :
    retained n r V X =
      ambient n r (changeFrame (frame n r V) (frame_gram n r V hg) hc) X := rfl

omit [DecidableEq d] in
theorem retained_same_rectangle {K : Type} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (P : K → M) (hH : ∀ i, (P i)ᴴ = P i) (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (place : Slot n → K) (hp : Function.Injective place)
    (hV : ∀ c j, P (place ⟨c, j⟩) * V c j = V c j)
    (a : UIndex n) (X : M)
    (hXL : P (place ⟨a.1, a.2.1⟩) * X = X) (hXR : X * P (place ⟨a.1, a.2.2⟩) = X) :
    retained n r V X = (((unitAt n r V a)ᴴ * X).trace / (r a.1 : ℂ)) • unitAt n r V a := by
  classical
  let loc (b : UIndex n) := (place ⟨b.1, b.2.1⟩, place ⟨b.1, b.2.2⟩)
  rw [retained_sum, Finset.sum_eq_single a]
  · intro b _ hb
    have hne : loc a ≠ loc b :=
      fun h => hb ((unit_locations_injective n place hp h).symm)
    have hTrace := trace_of_distinct_rectangles P hH hP X (unitAt n r V b)
      _ _ _ _ hne hXL hXR
      (unitAt_left_support n r V b _ (hV _ _))
      (unitAt_right_support n r V b _ (hH _) (hV _ _))
    rw [hTrace, zero_div, zero_smul]
  · simp

omit [DecidableEq d] in
theorem retained_missing_rectangle {K : Type} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (P : K → M) (hH : ∀ i, (P i)ᴴ = P i) (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (place : Slot n → K) (hV : ∀ c j, P (place ⟨c, j⟩) * V c j = V c j)
    (i j : K)
    (hMissing : ∀ a : UIndex n, (i, j) ≠ (place ⟨a.1, a.2.1⟩, place ⟨a.1, a.2.2⟩))
    (X : M) (hXL : P i * X = X) (hXR : X * P j = X) :
    retained n r V X = 0 := by
  rw [retained_sum]
  apply sum_eq_zero
  intro a _
  have h := trace_of_distinct_rectangles P hH hP X (unitAt n r V a)
    i j _ _ (hMissing a) hXL hXR
    (unitAt_left_support n r V a _ (hV _ _))
    (unitAt_right_support n r V a _ (hH _) (hV _ _))
  rw [h, zero_div, zero_smul]


section Complement

open ALTClassAlgebra CenterAtomTransport CenterBlockTwirl
local notation "I" => ModelIndex n r
local notation "N" m => nFull n m
local notation "RR" => rFull r

/-- The new full-matrix factor has a one-dimensional multiplicity slot:
its frame matrices are the individual columns of the complementary frame. -/
def augmented {m : ℕ} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (J : Matrix d (Fin m) ℂ) :
    ∀ c, Fin ((N m) c) → Matrix d (Fin (RR c)) ℂ
  | .some c, i => V c i
  | .none, i => Matrix.of fun a _ => J a i

omit [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem augmented_frame {m : ℕ} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (J : Matrix d (Fin m) ℂ) :
    frame (N m) RR (augmented n r V J) =
      (fromCols (frame n r V) J).submatrix id (complementIndex n r m) := by
  ext a ⟨c,i,j⟩
  cases c <;> rfl

theorem augmented_gram {m : ℕ} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (J : Matrix d (Fin m) ℂ) (hg : Gram n r V)
    (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - support n r V) :
    (frame (N m) RR (augmented n r V J))ᴴ * frame (N m) RR (augmented n r V J) = 1 := by
  let W := frame n r V
  let A := fromCols W J
  let e := complementIndex n r m
  have hW : Wᴴ * W = 1 := frame_gram n r V hg
  have ha : Aᴴ * A = 1 := full_gram n r W J hW hJ (hJc.trans (by rw [frame_cogram]))
  rw [augmented_frame, Matrix.conjTranspose_submatrix]
  change Aᴴ.submatrix e (Equiv.refl d) * A.submatrix (Equiv.refl d) e = _
  rw [Matrix.submatrix_mul_equiv, ha, Matrix.submatrix_one_equiv]

omit [Fintype d] [DecidableEq C] in
theorem augmented_cogram {m : ℕ} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (J : Matrix d (Fin m) ℂ) (hJc : J * Jᴴ = 1 - support n r V) :
    frame (N m) RR (augmented n r V J) * (frame (N m) RR (augmented n r V J))ᴴ = 1 := by
  rw [augmented_frame, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    full_cogram n r _ _ (hJc.trans (by rw [frame_cogram])), Matrix.submatrix_id_id]

omit [Fintype d] [DecidableEq d] in
private theorem reindex_conjugation {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B) (W : Matrix d B ℂ) (X : Matrix A A ℂ) :
    W * starReindex e X * Wᴴ = W.submatrix id e * X * (W.submatrix id e)ᴴ := by
  let W' := W.submatrix id e
  have hW : W'.submatrix id e.symm = W := by
    ext i j
    simp [W']
  have hW' : W'ᴴ.submatrix e.symm id = Wᴴ := by
    ext i j
    simp [W']
  change W * X.submatrix e.symm e.symm * Wᴴ = W' * X * W'ᴴ
  calc
    _ = (W'.submatrix id e.symm * X.submatrix e.symm e.symm) *
        W'ᴴ.submatrix e.symm id := by rw [hW, hW']
    _ = _ := by
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

theorem transport_augmented {m : ℕ} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (J : Matrix d (Fin m) ℂ) (hg : Gram n r V)
    (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - support n r V) :
    transport n r (frame n r V) J (frame_gram n r V hg) hJ
        (hJc.trans (by rw [frame_cogram])) =
      changeFrame (frame (N m) RR (augmented n r V J)) (augmented_gram n r V J hg hJ hJc)
        (augmented_cogram n r V J hJc) := by
  apply StarAlgEquiv.ext
  intro X
  change fromCols (frame n r V) J * starReindex (complementIndex n r m) X *
    (fromCols (frame n r V) J)ᴴ =
      frame (N m) RR (augmented n r V J) * X * (frame (N m) RR (augmented n r V J))ᴴ
  rw [augmented_frame]
  exact reindex_conjugation (complementIndex n r m) _ _

omit [DecidableEq d] in
theorem retained_class_sum (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (X : M) :
    retained n r V X = ∑ c, classes n r V c *
      amplify (R := Fin (r c)) (partialMean n r ((frame n r V)ᴴ * X * frame n r V) c) *
        (classes n r V c)ᴴ :=
  embed_transport_formula n r (classes n r V) _

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
private theorem augmented_mean_some {m : ℕ} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (J : Matrix d (Fin m) ℂ) (X : M) (c : C) :
    partialMean (N m) RR
        ((frame (N m) RR (augmented n r V J))ᴴ * X * frame (N m) RR (augmented n r V J)) (.some c) =
      partialMean n r ((frame n r V)ᴴ * X * frame n r V) c := by
  ext i j
  rfl

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
private theorem augmented_mean_none {m : ℕ} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (J : Matrix d (Fin m) ℂ) (X : M) :
    partialMean (N m) RR
        ((frame (N m) RR (augmented n r V J))ᴴ * X * frame (N m) RR (augmented n r V J)) .none =
      Jᴴ * X * J := by
  ext i j
  simp only [partialMean, Matrix.smul_apply, partialTraceRight_apply, block, submatrix_apply,
    smul_eq_mul]
  have h (k : Fin 1) :
      ((frame (N m) RR (augmented n r V J))ᴴ * X * frame (N m) RR (augmented n r V J))
        ⟨.none, i, k⟩ ⟨.none, j, k⟩ = (Jᴴ * X * J) i j := rfl
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  simp only [rFull, Nat.cast_one, inv_one, Fintype.sum_unique, one_mul]

private theorem amplify_one {m : ℕ} (Y : Matrix (Fin m) (Fin m) ℂ) :
    amplify (R := Fin 1) Y = Y.submatrix Prod.fst Prod.fst := by
  ext i j
  change Y i.1 j.1 * (1 : Matrix (Fin 1) (Fin 1) ℂ) i.2 j.2 = _
  have h : i.2 = j.2 := Subsingleton.elim _ _
  rw [Matrix.one_apply, ite_eq_left h, mul_one]
  rfl

omit [DecidableEq d] in
theorem retained_augmented {m : ℕ} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (J : Matrix d (Fin m) ℂ) (X : M) :
    retained (N m) RR (augmented n r V J) X = retained n r V X + J * (Jᴴ * X * J) * Jᴴ := by
  rw [retained_class_sum (N m) RR, Fintype.sum_option]
  have hNone :
      classes (N m) RR (augmented n r V J) .none *
        amplify (partialMean (N m) RR ((frame (N m) RR (augmented n r V J))ᴴ *
          X * frame (N m) RR (augmented n r V J)) .none) *
        (classes (N m) RR (augmented n r V J) .none)ᴴ = J * (Jᴴ * X * J) * Jᴴ := by
    rw [augmented_mean_none]
    change (J.submatrix id Prod.fst) * amplify (R := Fin 1) (Jᴴ * X * J) *
      (J.submatrix id Prod.fst)ᴴ = _
    rw [amplify_one, Matrix.conjTranspose_submatrix]
    let e : (Fin m × Fin 1) ≃ Fin m := Equiv.prodUnique _ _
    change (J.submatrix id e) * (Jᴴ * X * J).submatrix e e * Jᴴ.submatrix e id = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [hNone, add_comm, retained_class_sum n r]
  congr 1

theorem ambient_transport {m : ℕ} (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (J : Matrix d (Fin m) ℂ) (hg : Gram n r V)
    (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - support n r V) (X : M) :
    ambient (N m) RR (transport n r (frame n r V) J (frame_gram n r V hg) hJ
        (hJc.trans (by rw [frame_cogram]))) X =
      retained n r V X + (1 - support n r V) * X * (1 - support n r V) := by
  rw [transport_augmented n r V J hg hJ hJc]
  change retained (N m) RR (augmented n r V J) X = _
  rw [retained_augmented]
  congr 1
  calc
    _ = (J * Jᴴ) * X * (J * Jᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJc]

end Complement

end Papers.LowTotalDegree.BCSHalting.ALTCompletedClassExpectation
