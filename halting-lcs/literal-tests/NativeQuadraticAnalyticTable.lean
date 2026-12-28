import NativeQuadraticAnalyticFull


set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius Topology

/-! Control of both fixed table patterns and arbitrary permutation roots
from the very same basis-parametric five-family mean. -/
namespace HaltingLCS.NativeQuadraticAnalytic

open Matrix Filter Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendSplits HaltingLCSExtendTable HaltingLCSRootWords
open HaltingLCSExtendUniform
open HaltingLCS.DetectingSupport HaltingLCSCornerBoundary
open SlofstraSixRows (hsDistance hsDistance_symm hsDistance_right)
open HaltingLCS.LiteralTests

noncomputable section
variable (A : Type) (R : Rel A) (r : ℕ) (hr : 4 < r)
variable {D : Type} [Fintype D] [DecidableEq D]
variable (U : Table r → unitary (Matrix D D ℂ)) (π : PairRepr (D := D) A r hr) (B : Bases A R)

theorem table_defect_side (g h : Table r) :
    rootDefect A R r hr U π B ⟨.table,.inl (g,h)⟩ =
      hsDistance (U (g*h))
        (U g * U h) ^ 2 := by
  let a := U g * U h
  let b := U (g*h)
  have he : value (decodedName A r hr U π) (word B r hr ⟨.table,.inl (g,h)⟩) =
      a * b⁻¹ := by
    change value (decodedName A r hr U π) (tableWord g h) = _
    simp [tableWord, decodedName, value, HaltingConjugacyWords.eval, a, b, mul_assoc]
  have hd : hsDistance (a*b⁻¹) 1 = hsDistance a b := by
    simpa only [mul_assoc, inv_mul_cancel, one_mul, mul_one] using (hsDistance_right b (a*b⁻¹) 1).symm
  calc
    _ = hsDistance (a*b⁻¹) 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) he
    _ = hsDistance a b ^ 2 := congrArg (· ^ 2) hd
    _ = _ := congrArg (· ^ 2) (hsDistance_symm a b)

theorem top_identification_defect (p : TopPair r) :
    rootDefect A R r hr U π B ⟨.table,.inr p⟩ =
      hsDistance (U (Matrix.SpecialLinearGroup.transvection p.property 1))
        (rootValue A r hr π ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩
          (firstInclude A (firstUnit A))) ^ 2 := by
  let a := U (Matrix.SpecialLinearGroup.transvection p.property 1)
  let b := rootValue A r hr π ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩
    (firstInclude A (firstUnit A))
  have hb : decodedName A r hr U π (.root (.inl p.val.1) (.inl p.val.2)
      (topAllowed p.property) 1) = b :=
    decodedName_root A r hr U π ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩
      (firstInclude A (firstUnit A))
  have he : value (decodedName A r hr U π) (word B r hr ⟨.table,.inr p⟩) =
      a * b⁻¹ := by
    change value (decodedName A r hr U π) (idWord p.val.1 p.val.2 p.property) = _
    simp only [idWord, value, HaltingConjugacyWords.eval, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    change a * (decodedName A r hr U π
      (.root (.inl p.val.1) (.inl p.val.2) (topAllowed p.property) 1))⁻¹ = _
    rw [hb]
  have hd : hsDistance (a*b⁻¹) 1 = hsDistance a b := by
    simpa only [mul_assoc, inv_mul_cancel, one_mul, mul_one] using (hsDistance_right b (a*b⁻¹) 1).symm
  calc
    _ = hsDistance (a*b⁻¹) 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) he
    _ = _ := congrArg (· ^ 2) hd

def relabelRoot (σ : Permutations r) (q : Root r hr) : Root r hr :=
  ⟨(indexPerm r σ q.val.1,indexPerm r σ q.val.2),indexPerm_allowed hr σ q.property⟩

def permutationDefect (σ : Permutations r) (q : Root r hr) (a : V1 A) : ℝ :=
  hsDistance ((U (permTable r σ)) *
      rootValue A r hr π q (firstInclude A a) * (U (permTable r σ))⁻¹)
    (rootValue A r hr π (relabelRoot r hr σ q) (firstInclude A a))

theorem relabel_defect_side (σ : Permutations r) (q : Root r hr) (a : Seeds₁ B) :
    rootDefect A R r hr U π B ⟨.perm,(σ,q),a⟩ =
      permutationDefect A r hr U π σ q ((law₁ B).run a) ^ 2 := by
  let b := U (permTable r σ)
  let v := firstInclude A ((law₁ B).run a)
  let X := b * rootValue A r hr π q v * b⁻¹
  let Y := rootValue A r hr π (relabelRoot r hr σ q) v
  have hx : decodedName A r hr U π (.root q.val.1 q.val.2 q.property (coeff₁ B a)) =
      rootValue A r hr π q v := decodedName_root A r hr U π q v
  have hy : decodedName A r hr U π
      (.root (indexPerm r σ q.val.1) (indexPerm r σ q.val.2) (indexPerm_allowed hr σ q.property)
        (coeff₁ B a)) = Y := decodedName_root A r hr U π (relabelRoot r hr σ q) v
  have he : value (decodedName A r hr U π)
      (word B r hr ⟨.perm,(σ,q),a⟩) = X * Y⁻¹ := by
    change value (decodedName A r hr U π) (relabelWord σ q.val.1 q.val.2 q.property
      (coeff₁ B a)) = _
    simp only [relabelWord, value, HaltingConjugacyWords.eval, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    change b * (decodedName A r hr U π (.root q.val.1 q.val.2 q.property (coeff₁ B a)) *
      (b⁻¹ * (decodedName A r hr U π (.root (indexPerm r σ q.val.1) (indexPerm r σ q.val.2)
        (indexPerm_allowed hr σ q.property) (coeff₁ B a)))⁻¹)) = _
    rw [hx,hy]
    simp only [X,mul_assoc]
  have hd : hsDistance (X*Y⁻¹) 1 = hsDistance X Y := by
    simpa only [mul_assoc, inv_mul_cancel, one_mul, mul_one] using (hsDistance_right Y (X*Y⁻¹) 1).symm
  calc
    _ = hsDistance (X*Y⁻¹) 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) he
    _ = _ := congrArg (· ^ 2) hd

def tableBudget : ℝ := (5 * Fintype.card (TablePattern r) : ℝ) * rootMean A R r hr U π B
def permBudget : ℝ := (5 * Fintype.card (Permutations r × Root r hr) : ℝ) * rootMean A R r hr U π B

theorem table_pattern_sq (p : TablePattern r) :
    rootDefect A R r hr U π B ⟨.table,p⟩ ≤ tableBudget A R r hr U π B := by
  have hs := Finset.single_le_sum (f := fun p : TablePattern r =>
    rootDefect A R r hr U π B ⟨.table,p⟩) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  rw [← Fintype.card_mul_expect] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (family_defect_le A R r hr U π B .table)
    (by positivity)).trans_eq (by unfold tableBudget; ring))

variable [Nonempty D]
theorem perm_uniform_sq (σ : Permutations r) (q : Root r hr) (a : V1 A) :
    permutationDefect A r hr U π σ q a ^ 2 ≤ 4 * permBudget A R r hr U π B := by
  let c : (Permutations r × Root r hr) × Seeds₁ B → ℝ :=
    fun t => rootDefect A R r hr U π B ⟨.perm,t⟩
  have hm := pattern_le_mean c (fun _ => sq_nonneg _) (σ,q)
  have hf := family_defect_le A R r hr U π B .perm
  have hmean : (𝔼 z : Seeds₁ B, permutationDefect A r hr U π σ q ((law₁ B).run z) ^ 2) ≤
      permBudget A R r hr U π B := by
    calc
      _ ≤ (Fintype.card (Permutations r × Root r hr) : ℝ) * (𝔼 t, c t) := by
        simpa only [c, relabel_defect_side] using hm
      _ ≤ (Fintype.card (Permutations r × Root r hr) : ℝ) * (5 * rootMean A R r hr U π B) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = _ := by unfold permBudget; ring
  let K := B.first
  let : Fintype (V1 A) := Fintype.ofEquiv _ K.equivFun.symm.toEquiv
  have h := relabel_uniformity K (law₁ B).run (1/4) (by norm_num) (law₁ B).detects
    (1 : Matrix D D ℂ) one_ne_zero (U (permTable r σ))
    (rootValue A r hr π q ∘ firstInclude A)
    (rootValue A r hr π (relabelRoot r hr σ q) ∘ firstInclude A) 0
    (by intro x y; simp only [Function.comp_apply, map_add, rootValue_add])
    (by intro x y; simp only [Function.comp_apply, map_add, rootValue_add])
    (fun z => (boundary_one _).le) a
  simp only [atCorner_one_eq, Function.comp_apply] at h
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_left hmean (by norm_num))


end
end HaltingLCS.NativeQuadraticAnalytic

#print axioms HaltingLCS.NativeQuadraticAnalytic.table_pattern_sq
#print axioms HaltingLCS.NativeQuadraticAnalytic.perm_uniform_sq
