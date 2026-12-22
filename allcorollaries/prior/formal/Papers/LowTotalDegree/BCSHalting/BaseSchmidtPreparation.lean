module

public import Papers.LowTotalDegree.BCSHalting.BaseStrategyRows
public import Papers.LowTotalDegree.BCSHalting.RepetitionProof.Part07
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! Change a finite projective strategy to diagonal Schmidt bases without
changing its full outcome law. Purification, padding and local basis
changes preserve exact row legality and projectivity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSchmidtPreparation

open Matrix Finset WithLp QuantumParallelRepetition
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.L2Operator InnerProductSpace

variable {X Y C B d e : Type} [Fintype X] [Fintype Y] [Fintype C] [Fintype B]
variable [DecidableEq C] [DecidableEq B]

variable {G : Game X Y C B}

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq C] [DecidableEq B] in
theorem purified_isProjective (S : Strategy G) (hS : GameDilation.IsProjective S) :
    GameDilation.IsProjective (purifiedStrategy S) := by
  constructor
  · intro x a
    let A := (S.aliceMeasurement x).effect a ⊗ₖ
      (1 : Matrix (S.Alice × S.Bob) (S.Alice × S.Bob) ℂ)
    change A * A = A
    dsimp only [A]
    rw [← Matrix.mul_kronecker_mul, hS.1 x a, mul_one]
  · exact hS.2

omit [DecidableEq C] [DecidableEq B] in
theorem purified_legal (S : Strategy G) (legal : X → C → Prop)
    (h : ∀ x a, ¬ legal x a → (S.aliceMeasurement x).effect a = 0) :
    ∀ x a, ¬ legal x a → ((purifiedStrategy S).aliceMeasurement x).effect a = 0 := by
  intro x a hn
  change (S.aliceMeasurement x).effect a ⊗ₖ (1 : Matrix (S.Alice × S.Bob)
    (S.Alice × S.Bob) ℂ) = 0
  rw [h x a hn, Matrix.zero_kronecker]

variable [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

theorem twoBlock_effect (P : POVM C d) (Q : POVM C e) (c : C) :
    (twoBlockPOVM P Q).effect c = Matrix.fromBlocks (P.effect c) 0 0 (Q.effect c) := by
  ext (i | i) (j | j) <;>
    simp [twoBlockPOVM, reindexedPOVM, dependentBlockPOVM,
      Equiv.sumEquivSigmaBool, Matrix.blockDiagonal'_apply]

theorem twoBlock_idempotent (P : POVM C d) (Q : POVM C e)
    (hP : ∀ c, P.effect c * P.effect c = P.effect c)
    (hQ : ∀ c, Q.effect c * Q.effect c = Q.effect c) (c : C) :
    (twoBlockPOVM P Q).effect c * (twoBlockPOVM P Q).effect c = (twoBlockPOVM P Q).effect c := by
  simp [twoBlock_effect, Matrix.fromBlocks_multiply, hP, hQ]

theorem deterministic_idempotent (c a : C) :
    (deterministicOutcomePOVM (d := d) c).effect a *
      (deterministicOutcomePOVM (d := d) c).effect a =
      (deterministicOutcomePOVM (d := d) c).effect a := by
  by_cases ha : a = c <;> simp [deterministicOutcomePOVM, ha]

/-- Embed the rectangular pure vector on the left/right blocks, setting the
three other summands to zero. -/
def padVector (v : EuclideanSpace ℂ (d × e)) : EuclideanSpace ℂ ((d ⊕ e) × (d ⊕ e)) :=
  toLp 2 fun ij =>
    match ij with
    | (.inl i, .inr j) => v (i, j)
    | _ => 0

omit [DecidableEq d] [DecidableEq e] in
theorem padVector_norm (v : EuclideanSpace ℂ (d × e)) : ‖padVector v‖ = ‖v‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  simp [EuclideanSpace.norm_sq_eq, padVector, Fintype.sum_prod_type, Fintype.sum_sum_type]

private theorem quadratic_form {q : Type} [Fintype q] [DecidableEq q]
    (M : Matrix q q ℂ) (v : EuclideanSpace ℂ q) :
    quadraticExpectation (Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ) M) v =
      (star (ofLp v) ⬝ᵥ M.mulVec (ofLp v)).re := by
  unfold quadraticExpectation
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ((M.mulVec (ofLp v)) ⬝ᵥ star (ofLp v)).re = _
  rw [dotProduct_comm]

theorem padded_quadratic (v : EuclideanSpace ℂ (d × e)) (A : Matrix d d ℂ)
    (A' : Matrix e e ℂ) (B' : Matrix d d ℂ) (B : Matrix e e ℂ) :
    quadraticExpectation (Matrix.toEuclideanCLM (n := (d ⊕ e) × (d ⊕ e)) (𝕜 := ℂ)
      (Matrix.fromBlocks A 0 0 A' ⊗ₖ Matrix.fromBlocks B' 0 0 B)) (padVector v) =
      quadraticExpectation (Matrix.toEuclideanCLM (n := d × e) (𝕜 := ℂ) (A ⊗ₖ B)) v := by
  rw [quadratic_form, quadratic_form]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Fintype.sum_sum_type, padVector]

omit [DecidableEq C] [DecidableEq B] in
/-- Padding into the common square dimension and then reindexing the
orthonormal basis preserves every outcome probability. -/
theorem square_pure_form (z : EuclideanSpace ℂ (d × e)) (hn : ‖z‖ = 1)
    (P : X → POVM C d) (Q : Y → POVM B e)
    (a₀ : X → C) (b₀ : Y → B)
    (hP : ∀ x a, (P x).effect a * (P x).effect a = (P x).effect a)
    (hQ : ∀ y b, (Q y).effect b * (Q y).effect b = (Q y).effect b)
    (legal : X → C → Prop) (ha₀ : ∀ x, legal x (a₀ x))
    (hlegal : ∀ x a, ¬ legal x a → (P x).effect a = 0) :
    ∃ (m : ℕ) (z' : EuclideanSpace ℂ (Fin m × Fin m)) (hn' : ‖z'‖ = 1)
      (P' : X → POVM C (Fin m)) (Q' : Y → POVM B (Fin m)),
      GameDilation.IsProjective (pureVectorStrategy G z' hn' P' Q') ∧
      (∀ x a, ¬ legal x a → (P' x).effect a = 0) ∧
      ∀ x y a b, (pureVectorStrategy G z' hn' P' Q').outcomeProbability x y a b =
        (pureVectorStrategy G z hn P Q).outcomeProbability x y a b := by
  classical
  let m := Fintype.card (d ⊕ e)
  let U : (d ⊕ e) ≃ Fin m := Fintype.equivFin (d ⊕ e)
  let φ : (Fin m × Fin m) ≃ ((d ⊕ e) × (d ⊕ e)) := Equiv.prodCongr U.symm U.symm
  let z' : EuclideanSpace ℂ (Fin m × Fin m) := toLp 2 (ofLp (padVector z) ∘ φ)
  have hn' : ‖z'‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1) two_ne_zero).mp
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    calc
      _ = ∑ i, ‖padVector z i‖ ^ 2 := Equiv.sum_comp φ _
      _ = _ := by rw [← EuclideanSpace.norm_sq_eq, padVector_norm, hn, one_pow]
  let P₀ (x : X) := twoBlockPOVM (P x) (deterministicOutcomePOVM (d := e) (a₀ x))
  let Q₀ (y : Y) := twoBlockPOVM (deterministicOutcomePOVM (d := d) (b₀ y)) (Q y)
  let P' (x : X) := reindexedPOVM U (P₀ x)
  let Q' (y : Y) := reindexedPOVM U (Q₀ y)
  have hidem {A : Matrix (d ⊕ e) (d ⊕ e) ℂ} (hA : A * A = A) :
      A.submatrix U.symm U.symm * A.submatrix U.symm U.symm = A.submatrix U.symm U.symm := by
    rw [Matrix.submatrix_mul_equiv _ _ _ U.symm, hA]
  refine ⟨m, z', hn', P', Q', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x a
    exact hidem (twoBlock_idempotent _ _ (hP x) (deterministic_idempotent (a₀ x)) a)
  · intro y b
    exact hidem (twoBlock_idempotent _ _ (deterministic_idempotent (b₀ y)) (hQ y) b)
  · intro x a ha
    change ((P₀ x).effect a).submatrix U.symm U.symm = 0
    have he : a ≠ a₀ x := fun e => ha (e.symm ▸ ha₀ x)
    simp [P₀, twoBlock_effect, deterministicOutcomePOVM, he, hlegal x a ha]
  · intro x y a b
    rw [pureVectorStrategy_outcomeProbability, pureVectorStrategy_outcomeProbability]
    have h := reindexedMatrixQuadratic φ ((P₀ x).effect a ⊗ₖ (Q₀ y).effect b)
      (ofLp (padVector z))
    have hL : ((P' x).effect a ⊗ₖ (Q' y).effect b) =
        ((P₀ x).effect a ⊗ₖ (Q₀ y).effect b).submatrix φ φ := rfl
    rw [hL]
    change _ = _
    rw [h, ← quadratic_form]
    simp only [P₀, Q₀, twoBlock_effect]
    exact padded_quadratic _ _ _ _ _

omit [DecidableEq C] [DecidableEq B] in
private theorem quadratic_conjugate {q : Type} [Fintype q] [DecidableEq q]
    (M A : Matrix q q ℂ) (z : EuclideanSpace ℂ q) :
    quadraticExpectation (Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ) (Mᴴ * A * M)) z =
      quadraticExpectation (Matrix.toEuclideanCLM (n := q) (𝕜 := ℂ) A)
        (toLp 2 (M.mulVec (ofLp z))) := by
  rw [quadratic_form, quadratic_form]
  change (star (ofLp z) ⬝ᵥ (Mᴴ * A * M).mulVec (ofLp z)).re =
    (star (M.mulVec (ofLp z)) ⬝ᵥ A.mulVec (M.mulVec (ofLp z))).re
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

omit [DecidableEq C] [DecidableEq B] in
theorem unitaryConjugate_idem {q : Type} [Fintype q] [DecidableEq q]
    (U : Matrix.unitaryGroup q ℂ) (P : POVM C q)
    (h : ∀ c, P.effect c * P.effect c = P.effect c) (c : C) :
    (unitaryConjugatePOVM U P).effect c * (unitaryConjugatePOVM U P).effect c =
      (unitaryConjugatePOVM U P).effect c := by
  let F := Unitary.conjStarAlgAut ℂ _ (star U)
  have he : (unitaryConjugatePOVM U P).effect c = F (P.effect c) := by
    rw [show F (P.effect c) = star (U : Matrix q q ℂ) * P.effect c * (U : Matrix q q ℂ) from
      Unitary.conjStarAlgAut_star_apply U _]
    rfl
  rw [he, ← map_mul, h]

omit [DecidableEq C] [DecidableEq B] in
/-- For a pure vector on equal spaces, Schmidt decomposition and conjugation
of the two measurements preserve all outcomes exactly. -/
theorem diagonal_pure_form {m : ℕ}
    (z : EuclideanSpace ℂ (Fin m × Fin m)) (hz : ‖z‖ = 1)
    (P : X → POVM C (Fin m)) (Q : Y → POVM B (Fin m))
    (hP : ∀ x a, (P x).effect a * (P x).effect a = (P x).effect a)
    (hQ : ∀ y b, (Q y).effect b * (Q y).effect b = (Q y).effect b)
    (legal : X → C → Prop) (hlegal : ∀ x a, ¬ legal x a → (P x).effect a = 0) :
    ∃ (lam : Fin m → ℝ) (hn : ‖diagonalSchmidtState lam‖ = 1)
      (P' : X → POVM C (Fin m)) (Q' : Y → POVM B (Fin m)),
      (∀ i, 0 ≤ lam i) ∧
      GameDilation.IsProjective (pureVectorStrategy G (diagonalSchmidtState lam) hn P' Q') ∧
      (∀ x a, ¬ legal x a → (P' x).effect a = 0) ∧
      ∀ x y a b, (pureVectorStrategy G (diagonalSchmidtState lam) hn P' Q').outcomeProbability
        x y a b = (pureVectorStrategy G z hz P Q).outcomeProbability x y a b := by
  obtain ⟨lam, U, V, hlam, _, hz'⟩ := exists_proofUnitSchmidtDecomposition ⟨z, hz⟩
  change z = schmidtVector lam U V at hz'
  have hn : ‖diagonalSchmidtState lam‖ = 1 := by
    rw [← localUnitaryAction_norm U V, ← schmidtVector, ← hz', hz]
  let P' x := unitaryConjugatePOVM U (P x)
  let Q' y := unitaryConjugatePOVM V (Q y)
  refine ⟨lam, hn, P', Q', hlam, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun x a => unitaryConjugate_idem U _ (hP x) a
  · exact fun y b => unitaryConjugate_idem V _ (hQ y) b
  · intro x a ha
    change _ * (P x).effect a * _ = _
    rw [hlegal x a ha, Matrix.mul_zero, Matrix.zero_mul]
  · intro x y a b
    rw [pureVectorStrategy_outcomeProbability, pureVectorStrategy_outcomeProbability]
    have he := unitaryConjugatePOVM_jointEffect U V (P x) (Q y) a b
    change quadraticExpectation
      (Matrix.toEuclideanCLM (n := Fin m × Fin m) (𝕜 := ℂ) ((P' x).effect a ⊗ₖ (Q' y).effect b))
      (diagonalSchmidtState lam) = _
    rw [he, quadratic_conjugate]
    exact congrArg (quadraticExpectation _) hz'.symm

omit [DecidableEq C] [DecidableEq B] in
/-- Any finite mixed strategy with exact legal projective rows admits
diagonal Schmidt form with identical score and identical full outcome law. -/
theorem strategy_diagonal_form (S : Strategy G) (hS : GameDilation.IsProjective S)
    (legal : X → C → Prop) (a₀ : X → C) (b₀ : Y → B)
    (ha₀ : ∀ x, legal x (a₀ x))
    (hlegal : ∀ x a, ¬ legal x a → (S.aliceMeasurement x).effect a = 0) :
    ∃ (m : ℕ) (lam : Fin m → ℝ) (hn : ‖diagonalSchmidtState lam‖ = 1)
      (P : X → POVM C (Fin m)) (Q : Y → POVM B (Fin m)),
      (∀ i, 0 ≤ lam i) ∧
      GameDilation.IsProjective (pureVectorStrategy G (diagonalSchmidtState lam) hn P Q) ∧
      (∀ x a, ¬ legal x a → (P x).effect a = 0) ∧
      ∀ x y a b, (pureVectorStrategy G (diagonalSchmidtState lam) hn P Q).outcomeProbability
        x y a b = S.outcomeProbability x y a b := by
  classical
  let T := purifiedStrategy S
  have hT := purified_isProjective S hS
  obtain ⟨m, z, hz, P, Q, hPQ, hP, hOut⟩ := square_pure_form (G := G)
    (strategyPurificationVector S) (strategyPurificationVector_norm S)
    (fun x => purificationAlicePOVM (S.aliceMeasurement x)) S.bobMeasurement a₀ b₀
    hT.1 hT.2 legal ha₀ (purified_legal S legal hlegal)
  obtain ⟨lam, hn, P', Q', hlam, hPQ', hP', hOut'⟩ :=
    diagonal_pure_form (G := G) z hz P Q hPQ.1 hPQ.2 legal hP
  refine ⟨m, lam, hn, P', Q', hlam, hPQ', hP', ?_⟩
  intro x y a b
  exact (hOut' x y a b).trans ((hOut x y a b).trans (purifiedStrategy_outcomeProbability S x y a b))

end Papers.LowTotalDegree.BCSHalting.BaseSchmidtPreparation
