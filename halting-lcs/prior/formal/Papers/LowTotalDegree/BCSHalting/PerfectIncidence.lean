module

public import Papers.LowTotalDegree.BCSHalting.RepetitionProof.Part01

/-! The perfect-strategy adapter uses the manuscript's directed law and
allows complex row operators. The diagonal sum calculation below follows
MIPRE/LCS/EPR.lean (Vidick et al., Apache-2.0, pinned commit
5926bdff5db621f44682a101007ef2fe3ae8d970). -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PerfectIncidence

open Matrix Finset WithLp QuantumParallelRepetition
open scoped BigOperators Kronecker ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

private theorem sum_pair_diag {m : ℕ} (f : Fin m → Fin m → ℂ) :
    (∑ x : Fin m × Fin m, if x.1 = x.2 then f x.1 x.2 else 0) = ∑ k, f k k := by
  rw [← Finset.sum_filter]
  have hdiag : (Finset.univ.filter fun x : Fin m × Fin m => x.1 = x.2) =
      (Finset.univ : Finset (Fin m)).diag := by
    ext x
    simp [Finset.mem_diag]
  rw [hdiag, Finset.sum_diag]

/-- Acting on the normalized EPR vector contracts the second matrix after transposition. -/
theorem epr_mulVec_eq {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℂ)
    (q : Fin m × Fin m) :
    ((M ⊗ₖ N) *ᵥ ofLp (ePRState m)) q =
      (↑((Real.sqrt (m : ℝ))⁻¹) : ℂ) * (M * N.transpose) q.1 q.2 := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.transpose_apply]
  have h := sum_pair_diag (m := m)
    (fun k l => (↑((Real.sqrt (m : ℝ))⁻¹) : ℂ) * (M q.1 k * N q.2 l))
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  change M q.1 x.1 * N q.2 x.2 *
      (if x.1 = x.2 then (↑((Real.sqrt (m : ℝ))⁻¹) : ℂ) else 0) = _
  split <;> ring

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Any normalized supported-incidence law is allowed. The vanishing product
criterion includes illegal rows and consistency mismatches. -/
theorem exists_perfect_of_incidence_products {m : ℕ} (hm : 0 < m)
    (G : Game X Y A B) (PA : X → POVM A (Fin m)) (PB : Y → POVM B (Fin m))
    (h : ∀ x y a b, 0 < G.questionWeight x y → G.predicate x y a b = false →
      (PA x).effect a * ((PB y).effect b).transpose = 0) :
    ∃ S : Strategy G, S.winProbability = 1 := by
  let S := pureVectorStrategy G (ePRState m) (ePRState_norm m hm) PA PB
  refine ⟨S, ?_⟩
  unfold Strategy.winProbability
  rw [← G.weight_normalized]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : G.questionWeight x y = 0
  · simp [hxy]
  have hp : 0 < G.questionWeight x y :=
    lt_of_le_of_ne (G.weight_nonneg x y) (Ne.symm hxy)
  conv_rhs => rw [← mul_one (G.questionWeight x y), ← S.outcomeProbability_normalized x y]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  cases he : G.predicate x y a b with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    change 0 =
      (pureVectorStrategy G (ePRState m) (ePRState_norm m hm) PA PB).outcomeProbability x y a b
    rw [pureVectorStrategy_outcomeProbability]
    have hz : Matrix.toEuclideanCLM (n := Fin m × Fin m) (𝕜 := ℂ)
        ((PA x).effect a ⊗ₖ (PB y).effect b) (ePRState m) = 0 := by
      ext q
      change (((PA x).effect a ⊗ₖ (PB y).effect b) *ᵥ ofLp (ePRState m)) q = 0
      rw [epr_mulVec_eq, h x y a b hp he, Matrix.zero_apply, mul_zero]
    simp [quadraticExpectation, hz]

/-- Transposition preserves a POVM in the fixed EPR basis. -/
def transposePOVM {m : ℕ} (M : POVM A (Fin m)) : POVM A (Fin m) where
  effect a := (M.effect a).transpose
  positive a := (M.positive a).transpose
  complete := by rw [← Matrix.transpose_sum, M.complete, Matrix.transpose_one]

/-- Use the transposed row measurement, as in the manuscript. No real-valued
matrix or symmetry assumption on the original operators is needed. -/
theorem exists_perfect_of_transposed_rows {m : ℕ} (hm : 0 < m)
    (G : Game X Y A B) (P : X → POVM A (Fin m)) (Q : Y → POVM B (Fin m))
    (h : ∀ x y a b, 0 < G.questionWeight x y → G.predicate x y a b = false →
      (Q y).effect b * (P x).effect a = 0) :
    ∃ S : Strategy G, S.winProbability = 1 := by
  apply exists_perfect_of_incidence_products hm G (fun x => transposePOVM (P x)) Q
  intro x y a b hxy hbad
  change ((P x).effect a).transpose * ((Q y).effect b).transpose = 0
  rw [← Matrix.transpose_mul, h x y a b hxy hbad, Matrix.transpose_zero]

/-- Opposite outcomes of one observable cannot contribute to the same incidence. -/
theorem mul_eq_zero_of_eigenvalue_ne {m : ℕ} (P Q V : Matrix (Fin m) (Fin m) ℂ)
    {a b : ℂ} (hab : a ≠ b) (hQ : Q * V = a • Q) (hP : V * P = b • P) :
    Q * P = 0 := by
  have h : a • (Q * P) = b • (Q * P) := calc
    _ = (Q * V) * P := by rw [hQ, smul_mul_assoc]
    _ = Q * (V * P) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [hP, Matrix.mul_smul]
  apply (smul_eq_zero.mp (show (a - b) • (Q * P) = 0 by rw [sub_smul, h, sub_self])).resolve_left
  exact sub_ne_zero.mpr hab

end Papers.LowTotalDegree.BCSHalting.PerfectIncidence
