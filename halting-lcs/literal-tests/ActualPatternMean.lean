import ActualPatternDefects

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.LiteralTests
open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open SlofstraSixRows (hsDistance)

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable {D : Type} [Fintype D] [DecidableEq D]
variable (U : JN T r hr mark → unitary (Matrix D D ℂ))
variable (π : PairRepr (D := D) T r hr)

abbrev S1 := (firstLaw T).Seed
abbrev S2 := S1 T × S1 T

theorem family_defect_le (f : Family) :
    (𝔼 a : Seeds r hr (relLaw T).Seed (S1 T) (S2 T) f, rootDefect T r hr mark U π ⟨f,a⟩) ≤
      5 * rootMean T r hr mark U π :=
  family_le_mean r hr _ _ _ (fun f a => rootDefect T r hr mark U π ⟨f,a⟩)
    (fun _ _ => sq_nonneg _) f

theorem rel_mean_bound :
    (𝔼 a : (relLaw T).Seed, hsDistance (rootValue T r hr π (relPair r hr)
      (relInclude T ((relLaw T).run a))) 1 ^ 2) ≤ 5 * rootMean T r hr mark U π := by
  have h := family_defect_le T r hr mark U π .rel
  simpa only [rel_defect] using h

theorem comm_pattern_mean_bound (q : Compat r hr) :
    (𝔼 a : S2 T × S2 T,
      hsDistance (rootValue T r hr π q.val.1 (secondLaw T a.1) *
        rootValue T r hr π q.val.2 (secondLaw T a.2))
      (rootValue T r hr π q.val.2 (secondLaw T a.2) *
        rootValue T r hr π q.val.1 (secondLaw T a.1)) ^ 2) ≤
      (5 * Fintype.card (Compat r hr) : ℝ) * rootMean T r hr mark U π := by
  let c : Compat r hr × (S2 T × S2 T) → ℝ := fun a => rootDefect T r hr mark U π ⟨.comm,a⟩
  have h := pattern_le_mean c (fun _ => sq_nonneg _) q
  have hf := family_defect_le T r hr mark U π .comm
  calc
    _ = 𝔼 a : S2 T × S2 T, c (q,a) := by
      apply Finset.expect_congr rfl
      rintro ⟨a,b⟩ _
      exact (comm_defect T r hr mark U π q a b).symm
    _ ≤ (Fintype.card (Compat r hr) : ℝ) * (𝔼 a, c a) := h
    _ ≤
        (Fintype.card (Compat r hr) : ℝ) * (5 * rootMean T r hr mark U π) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

theorem mul_pattern_mean_bound (q : Chain r hr) :
    (𝔼 a : S1 T × S1 T,
      hsDistance (rootValue T r hr π (chainLeft r hr q) (firstInclude T ((firstLaw T).run a.1)) *
        rootValue T r hr π (chainRight r hr q) (firstInclude T ((firstLaw T).run a.2)))
      (rootValue T r hr π (chainOut r hr q) (secondLaw T a) *
        rootValue T r hr π (chainRight r hr q) (firstInclude T ((firstLaw T).run a.2)) *
        rootValue T r hr π (chainLeft r hr q) (firstInclude T ((firstLaw T).run a.1))) ^ 2) ≤
      (5 * Fintype.card (Chain r hr) : ℝ) * rootMean T r hr mark U π := by
  let c : Chain r hr × (S1 T × S1 T) → ℝ := fun a => rootDefect T r hr mark U π ⟨.mul,a⟩
  have h := pattern_le_mean c (fun _ => sq_nonneg _) q
  have hf := family_defect_le T r hr mark U π .mul
  calc
    _ = 𝔼 a : S1 T × S1 T, c (q,a) := by
      apply Finset.expect_congr rfl
      rintro ⟨a,b⟩ _
      exact (mul_defect T r hr mark U π q a b).symm
    _ ≤ (Fintype.card (Chain r hr) : ℝ) * (𝔼 a, c a) := h
    _ ≤
        (Fintype.card (Chain r hr) : ℝ) * (5 * rootMean T r hr mark U π) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.comm_pattern_mean_bound
#print axioms HaltingLCS.LiteralTests.mul_pattern_mean_bound
