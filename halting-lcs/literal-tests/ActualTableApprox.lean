import ActualApproxRoots
import CornerDetectingUnary

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius Topology

namespace HaltingLCS.LiteralTests
open Matrix Filter Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendSplits HaltingLCSExtendTable HaltingLCSRootWords
open HaltingLCSExtendUniform HaltingLCSExtendTraceGerm HaltingLCSExtendGerm
open HaltingLCS.DetectingSupport HaltingLCSCornerBoundary
open SlofstraSixRows (hsDistance hsDistance_symm hsDistance_right)
open BaseRestrictionGap

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable {D : Type} [Fintype D] [DecidableEq D]
variable (U₀ : JN T r hr mark → U D) (π : PairRepr (D := D) T r hr)

def binaryVal (g : Table r) : U D := U₀ (.inl (.inl g))

theorem table_defect_side (g h : Table r) :
    rootDefect T r hr mark U₀ π ⟨.table,.inl (g,h)⟩ =
      hsDistance (binaryVal T r hr mark U₀ (g*h))
        (binaryVal T r hr mark U₀ g * binaryVal T r hr mark U₀ h) ^ 2 := by
  let a := binaryVal T r hr mark U₀ g * binaryVal T r hr mark U₀ h
  let b := binaryVal T r hr mark U₀ (g*h)
  have he : value (decodedName T r hr mark U₀ π) (wordFor T r hr ⟨.table,.inl (g,h)⟩) =
      a * b⁻¹ := by
    change value (decodedName T r hr mark U₀ π) (tableWord g h) = _
    simp [tableWord, decodedName, value, HaltingConjugacyWords.eval, a, b, binaryVal, mul_assoc]
  have hd : hsDistance (a*b⁻¹) 1 = hsDistance a b := by
    simpa only [mul_assoc, inv_mul_cancel, one_mul, mul_one] using (hsDistance_right b (a*b⁻¹) 1).symm
  calc
    _ = hsDistance (a*b⁻¹) 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) he
    _ = hsDistance a b ^ 2 := congrArg (· ^ 2) hd
    _ = _ := congrArg (· ^ 2) (hsDistance_symm a b)

theorem top_identification_defect (p : TopPair r) :
    rootDefect T r hr mark U₀ π ⟨.table,.inr p⟩ =
      hsDistance (binaryVal T r hr mark U₀ (Matrix.SpecialLinearGroup.transvection p.property 1))
        (rootValue T r hr π ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩
          (firstInclude T (firstUnit T))) ^ 2 := by
  let a := binaryVal T r hr mark U₀ (Matrix.SpecialLinearGroup.transvection p.property 1)
  let b := rootValue T r hr π ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩
    (firstInclude T (firstUnit T))
  have hb : decodedName T r hr mark U₀ π (.root (.inl p.val.1) (.inl p.val.2)
      (topAllowed p.property) 1) = b :=
    decodedName_root T r hr mark U₀ π ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩
      (firstInclude T (firstUnit T))
  have he : value (decodedName T r hr mark U₀ π) (wordFor T r hr ⟨.table,.inr p⟩) =
      a * b⁻¹ := by
    change value (decodedName T r hr mark U₀ π) (idWord p.val.1 p.val.2 p.property) = _
    simp only [idWord, value, HaltingConjugacyWords.eval, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    change a * (decodedName T r hr mark U₀ π
      (.root (.inl p.val.1) (.inl p.val.2) (topAllowed p.property) 1))⁻¹ = _
    rw [hb]
  have hd : hsDistance (a*b⁻¹) 1 = hsDistance a b := by
    simpa only [mul_assoc, inv_mul_cancel, one_mul, mul_one] using (hsDistance_right b (a*b⁻¹) 1).symm
  calc
    _ = hsDistance (a*b⁻¹) 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) he
    _ = _ := congrArg (· ^ 2) hd

def relabelRoot (σ : Permutations r) (q : Root r hr) : Root r hr :=
  ⟨(indexPerm r σ q.val.1,indexPerm r σ q.val.2),indexPerm_allowed hr σ q.property⟩

def permutationDefect (σ : Permutations r) (q : Root r hr) (a : V1 T) : ℝ :=
  hsDistance ((binaryVal T r hr mark U₀ (permTable r σ)) *
      rootValue T r hr π q (firstInclude T a) * (binaryVal T r hr mark U₀ (permTable r σ))⁻¹)
    (rootValue T r hr π (relabelRoot r hr σ q) (firstInclude T a))

theorem relabel_defect_side (σ : Permutations r) (q : Root r hr) (a : S1 T) :
    rootDefect T r hr mark U₀ π ⟨.perm,(σ,q),a⟩ =
      permutationDefect T r hr mark U₀ π σ q ((firstLaw T).run a) ^ 2 := by
  let b := binaryVal T r hr mark U₀ (permTable r σ)
  let v := firstInclude T ((firstLaw T).run a)
  let X := b * rootValue T r hr π q v * b⁻¹
  let Y := rootValue T r hr π (relabelRoot r hr σ q) v
  have hx : decodedName T r hr mark U₀ π (.root q.val.1 q.val.2 q.property (firstCoeff T a)) =
      rootValue T r hr π q v := decodedName_root T r hr mark U₀ π q v
  have hy : decodedName T r hr mark U₀ π
      (.root (indexPerm r σ q.val.1) (indexPerm r σ q.val.2) (indexPerm_allowed hr σ q.property)
        (firstCoeff T a)) = Y := decodedName_root T r hr mark U₀ π (relabelRoot r hr σ q) v
  have he : value (decodedName T r hr mark U₀ π)
      (wordFor T r hr ⟨.perm,(σ,q),a⟩) = X * Y⁻¹ := by
    change value (decodedName T r hr mark U₀ π) (relabelWord σ q.val.1 q.val.2 q.property
      (firstCoeff T a)) = _
    simp only [relabelWord, value, HaltingConjugacyWords.eval, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    change b * (decodedName T r hr mark U₀ π (.root q.val.1 q.val.2 q.property (firstCoeff T a)) *
      (b⁻¹ * (decodedName T r hr mark U₀ π (.root (indexPerm r σ q.val.1) (indexPerm r σ q.val.2)
        (indexPerm_allowed hr σ q.property) (firstCoeff T a)))⁻¹)) = _
    rw [hx,hy]
    simp only [X,mul_assoc]
  have hd : hsDistance (X*Y⁻¹) 1 = hsDistance X Y := by
    simpa only [mul_assoc, inv_mul_cancel, one_mul, mul_one] using (hsDistance_right Y (X*Y⁻¹) 1).symm
  calc
    _ = hsDistance (X*Y⁻¹) 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) he
    _ = _ := congrArg (· ^ 2) hd

def tableBudget : ℝ := (5 * Fintype.card (TablePattern r) : ℝ) * rootMean T r hr mark U₀ π
def permBudget : ℝ := (5 * Fintype.card (Permutations r × Root r hr) : ℝ) * rootMean T r hr mark U₀ π

theorem table_pattern_sq (p : TablePattern r) :
    rootDefect T r hr mark U₀ π ⟨.table,p⟩ ≤ tableBudget T r hr mark U₀ π := by
  have hs := Finset.single_le_sum (f := fun p : TablePattern r =>
    rootDefect T r hr mark U₀ π ⟨.table,p⟩) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  rw [← Fintype.card_mul_expect] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (family_defect_le T r hr mark U₀ π .table)
    (by positivity)).trans_eq (by unfold tableBudget; ring))

variable [Nonempty D]
theorem perm_uniform_sq (σ : Permutations r) (q : Root r hr) (a : V1 T) :
    permutationDefect T r hr mark U₀ π σ q a ^ 2 ≤ 4 * permBudget T r hr mark U₀ π := by
  let c : (Permutations r × Root r hr) × S1 T → ℝ :=
    fun t => rootDefect T r hr mark U₀ π ⟨.perm,t⟩
  have hm := pattern_le_mean c (fun _ => sq_nonneg _) (σ,q)
  have hf := family_defect_le T r hr mark U₀ π .perm
  have hmean : (𝔼 z : S1 T, permutationDefect T r hr mark U₀ π σ q ((firstLaw T).run z) ^ 2) ≤
      permBudget T r hr mark U₀ π := by
    calc
      _ ≤ (Fintype.card (Permutations r × Root r hr) : ℝ) * (𝔼 t, c t) := by
        simpa only [c, relabel_defect_side] using hm
      _ ≤ (Fintype.card (Permutations r × Root r hr) : ℝ) * (5 * rootMean T r hr mark U₀ π) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = _ := by unfold permBudget; ring
  let B := firstBasis T
  let : Fintype (V1 T) := Fintype.ofEquiv _ B.equivFun.symm.toEquiv
  have h := relabel_uniformity B (firstLaw T).run (1/4) (by norm_num) (firstLaw T).detects
    (1 : Matrix D D ℂ) one_ne_zero (binaryVal T r hr mark U₀ (permTable r σ))
    (rootValue T r hr π q ∘ firstInclude T)
    (rootValue T r hr π (relabelRoot r hr σ q) ∘ firstInclude T) 0
    (by intro x y; simp only [Function.comp_apply, map_add, rootValue_add])
    (by intro x y; simp only [Function.comp_apply, map_add, rootValue_add])
    (fun z => (boundary_one _).le) a
  simp only [atCorner_one_eq, Function.comp_apply] at h
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_left hmean (by norm_num))

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.table_defect_side
#print axioms HaltingLCS.LiteralTests.top_identification_defect
#print axioms HaltingLCS.LiteralTests.perm_uniform_sq
