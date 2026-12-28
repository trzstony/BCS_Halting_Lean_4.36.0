import NativeQuadraticAnalyticFive
import MeanPatterns
import CornerDetectingAssembly
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendUniform

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius commutatorElement

/-! The sampled-to-full analytic layer only requires a chosen pair of
binary bases, not equality of the two coefficient laws with a default
basis. The table assignment and pair representations are already rounded. -/

namespace HaltingLCS.NativeQuadraticAnalytic

open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable
open HaltingLCS.DetectingSupport HaltingLCSExtendUniform HaltingLCSCornerBoundary
open SlofstraSixRows (hsDistance hsDistance_right)
open MatrixGroupWords (wordComm value_wordComm)
open HaltingLCS.LiteralTests

noncomputable section
variable (A : Type) (R : Rel A) (r : ℕ) (hr : 4 < r)
variable {D : Type} [Fintype D] [DecidableEq D]
variable (U : Table r → unitary (Matrix D D ℂ))
abbrev PairRepr := Root r hr → Multiplicative (V2 A) →* unitary (Matrix D D ℂ)
def rootValue (π : PairRepr (D := D) A r hr) (q : Root r hr) (a : V2 A) :
    unitary (Matrix D D ℂ) := π q (Multiplicative.ofAdd a)
theorem rootValue_add (π : PairRepr (D := D) A r hr) (q : Root r hr) (a b : V2 A) :
    rootValue A r hr π q (a+b) = rootValue A r hr π q a * rootValue A r hr π q b :=
  (π q).map_mul _ _
def firstInclude : V1 A →ₗ[ZMod 2] V2 A :=
  Submodule.inclusion (coefficients_mono (by decide : 2 ≤ 4))
def relInclude : R →ₗ[ZMod 2] V2 A := (firstInclude A).comp R.subtype
def firstUnit : V1 A := coefficientWord 2 [] (by simp)
variable (π : PairRepr (D := D) A r hr)

def decodedName : RawName (A := A) r hr → unitary (Matrix D D ℂ) := by
  classical
  exact fun
    | .binary g => U g
    | .root i j h a => if ha : a ∈ V2 A then rootValue A r hr π ⟨(i,j),h⟩ ⟨a,ha⟩ else 1

theorem decodedName_root (q : Root r hr) (a : V2 A) :
    decodedName A r hr U π (.root q.val.1 q.val.2 q.property a.val) =
      rootValue A r hr π q a := by
  simp only [decodedName, dite_eq_left a.property]

def relPair : Root r hr := ⟨(i0 r hr,i1 r hr),h01 r hr⟩

def chainLeft (q : Chain r hr) : Root r hr := ⟨(q.val.1,q.val.2.1),q.property.1⟩
def chainRight (q : Chain r hr) : Root r hr := ⟨(q.val.2.1,q.val.2.2),q.property.2.1⟩
def chainOut (q : Chain r hr) : Root r hr := ⟨(q.val.1,q.val.2.2),q.property.2.2⟩


variable (B : Bases A R)

def rootDefect (s : Trial B r hr) : ℝ :=
  hsDistance (value (decodedName A r hr U π) (word B r hr s)) 1 ^ 2

def rootMean : ℝ := ∑ s, (weight B r hr s : ℝ) * rootDefect A R r hr U π B s

theorem word_root_value (q : Root r hr) (a : V2 A) :
    value (decodedName A r hr U π) (relWord q.val.1 q.val.2 q.property a.val) =
      rootValue A r hr π q a := by
  unfold relWord letter
  rw [value_cons]
  simp [value, HaltingConjugacyWords.eval, decodedName_root]

theorem rel_defect (a : (lawR B).Seed) :
    rootDefect A R r hr U π B ⟨.rel,a⟩ =
      hsDistance (rootValue A r hr π (relPair r hr) (relInclude A R ((lawR B).run a))) 1 ^ 2 := by
  have h : value (decodedName A r hr U π) (word B r hr ⟨.rel,a⟩) =
      rootValue A r hr π (relPair r hr) (relInclude A R ((lawR B).run a)) :=
    word_root_value A r hr U π (relPair r hr) (relInclude A R ((lawR B).run a))
  exact congrArg (fun x => hsDistance x 1 ^ 2) h

theorem comm_defect (q : Compat r hr)
    (a b : (law₁ B).Seed × (law₁ B).Seed) :
    rootDefect A R r hr U π B ⟨.comm,q,a,b⟩ =
      hsDistance (rootValue A r hr π q.val.1 (secondRun B a) *
        rootValue A r hr π q.val.2 (secondRun B b))
      (rootValue A r hr π q.val.2 (secondRun B b) *
        rootValue A r hr π q.val.1 (secondRun B a)) ^ 2 := by
  let X := rootValue A r hr π q.val.1 (secondRun B a)
  let Y := rootValue A r hr π q.val.2 (secondRun B b)
  have hx : value (decodedName A r hr U π)
      (relWord q.val.1.val.1 q.val.1.val.2 q.val.1.property (coeff₂ B a)) = X :=
    word_root_value A r hr U π q.val.1 (secondRun B a)
  have hy : value (decodedName A r hr U π)
      (relWord q.val.2.val.1 q.val.2.val.2 q.val.2.property (coeff₂ B b)) = Y :=
    word_root_value A r hr U π q.val.2 (secondRun B b)
  have he : value (decodedName A r hr U π) (word B r hr ⟨.comm,q,a,b⟩) = ⁅X,Y⁆ := by
    change value (decodedName A r hr U π)
      (wordComm (relWord q.val.1.val.1 q.val.1.val.2 q.val.1.property (coeff₂ B a))
        (relWord q.val.2.val.1 q.val.2.val.2 q.val.2.property (coeff₂ B b))) = _
    rw [value_wordComm, hx, hy]
    rfl
  calc
    _ = hsDistance ⁅X,Y⁆ 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) he
    _ = _ := congrArg (fun x => x ^ 2) (by simpa only [one_mul] using productDistance_eq X Y 1)

theorem mul_defect (q : Chain r hr) (a b : (law₁ B).Seed) :
    rootDefect A R r hr U π B ⟨.mul,q,a,b⟩ =
      hsDistance (rootValue A r hr π (chainLeft r hr q) (firstInclude A ((law₁ B).run a)) *
        rootValue A r hr π (chainRight r hr q) (firstInclude A ((law₁ B).run b)))
      (rootValue A r hr π (chainOut r hr q) (secondRun B (a,b)) *
        rootValue A r hr π (chainRight r hr q) (firstInclude A ((law₁ B).run b)) *
        rootValue A r hr π (chainLeft r hr q) (firstInclude A ((law₁ B).run a))) ^ 2 := by
  let X := rootValue A r hr π (chainLeft r hr q) (firstInclude A ((law₁ B).run a))
  let Y := rootValue A r hr π (chainRight r hr q) (firstInclude A ((law₁ B).run b))
  let Z := rootValue A r hr π (chainOut r hr q) (secondRun B (a,b))
  have hx : value (decodedName A r hr U π)
      (relWord q.val.1 q.val.2.1 q.property.1 (coeff₁ B a)) = X :=
    word_root_value A r hr U π (chainLeft r hr q) (firstInclude A ((law₁ B).run a))
  have hy : value (decodedName A r hr U π)
      (relWord q.val.2.1 q.val.2.2 q.property.2.1 (coeff₁ B b)) = Y :=
    word_root_value A r hr U π (chainRight r hr q) (firstInclude A ((law₁ B).run b))
  have hz : decodedName A r hr U π (.root q.val.1 q.val.2.2 q.property.2.2
      (coeff₁ B a * coeff₁ B b)) = Z :=
    decodedName_root A r hr U π (chainOut r hr q) (secondRun B (a,b))
  have hW : value (decodedName A r hr U π) (word B r hr ⟨.mul,q,a,b⟩) = ⁅X,Y⁆ * Z⁻¹ := by
    change value (decodedName A r hr U π) ((wordComm
      (relWord q.val.1 q.val.2.1 q.property.1 (coeff₁ B a))
      (relWord q.val.2.1 q.val.2.2 q.property.2.1 (coeff₁ B b))) ++
      [(.root q.val.1 q.val.2.2 q.property.2.2 (coeff₁ B a * coeff₁ B b),true)]) = _
    rw [value_append, value_wordComm, hx, hy]
    simp only [value, HaltingConjugacyWords.eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    change _ * (decodedName A r hr U π (.root q.val.1 q.val.2.2 q.property.2.2
      (coeff₁ B a * coeff₁ B b)))⁻¹ = _
    rw [hz]
    rfl
  have hd : hsDistance (⁅X,Y⁆ * Z⁻¹) 1 = hsDistance ⁅X,Y⁆ Z := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using (hsDistance_right Z (⁅X,Y⁆ * Z⁻¹) 1).symm
  calc
    _ = hsDistance (⁅X,Y⁆ * Z⁻¹) 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) hW
    _ = hsDistance ⁅X,Y⁆ Z ^ 2 := congrArg (fun x => x ^ 2) hd
    _ = _ := congrArg (fun x => x ^ 2) (productDistance_eq X Y Z)

theorem family_defect_le (f : Family) :
    (𝔼 a : Seeds r hr (lawR B).Seed (Seeds₁ B) (Seeds₂ B) f, rootDefect A R r hr U π B ⟨f,a⟩) ≤
      5 * rootMean A R r hr U π B :=
  family_le_mean r hr _ _ _ (fun f a => rootDefect A R r hr U π B ⟨f,a⟩)
    (fun _ _ => sq_nonneg _) f

theorem rel_mean_bound :
    (𝔼 a : (lawR B).Seed, hsDistance (rootValue A r hr π (relPair r hr)
      (relInclude A R ((lawR B).run a))) 1 ^ 2) ≤ 5 * rootMean A R r hr U π B := by
  have h := family_defect_le A R r hr U π B .rel
  simpa only [rel_defect] using h

theorem comm_pattern_mean_bound (q : Compat r hr) :
    (𝔼 a : Seeds₂ B × Seeds₂ B,
      hsDistance (rootValue A r hr π q.val.1 (secondRun B a.1) *
        rootValue A r hr π q.val.2 (secondRun B a.2))
      (rootValue A r hr π q.val.2 (secondRun B a.2) *
        rootValue A r hr π q.val.1 (secondRun B a.1)) ^ 2) ≤
      (5 * Fintype.card (Compat r hr) : ℝ) * rootMean A R r hr U π B := by
  let c : Compat r hr × (Seeds₂ B × Seeds₂ B) → ℝ := fun a => rootDefect A R r hr U π B ⟨.comm,a⟩
  have h := pattern_le_mean c (fun _ => sq_nonneg _) q
  have hf := family_defect_le A R r hr U π B .comm
  calc
    _ = 𝔼 a : Seeds₂ B × Seeds₂ B, c (q,a) := by
      apply Finset.expect_congr rfl
      rintro ⟨a,b⟩ _
      exact (comm_defect A R r hr U π B q a b).symm
    _ ≤ (Fintype.card (Compat r hr) : ℝ) * (𝔼 a, c a) := h
    _ ≤
        (Fintype.card (Compat r hr) : ℝ) * (5 * rootMean A R r hr U π B) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

theorem mul_pattern_mean_bound (q : Chain r hr) :
    (𝔼 a : Seeds₁ B × Seeds₁ B,
      hsDistance (rootValue A r hr π (chainLeft r hr q) (firstInclude A ((law₁ B).run a.1)) *
        rootValue A r hr π (chainRight r hr q) (firstInclude A ((law₁ B).run a.2)))
      (rootValue A r hr π (chainOut r hr q) (secondRun B a) *
        rootValue A r hr π (chainRight r hr q) (firstInclude A ((law₁ B).run a.2)) *
        rootValue A r hr π (chainLeft r hr q) (firstInclude A ((law₁ B).run a.1))) ^ 2) ≤
      (5 * Fintype.card (Chain r hr) : ℝ) * rootMean A R r hr U π B := by
  let c : Chain r hr × (Seeds₁ B × Seeds₁ B) → ℝ := fun a => rootDefect A R r hr U π B ⟨.mul,a⟩
  have h := pattern_le_mean c (fun _ => sq_nonneg _) q
  have hf := family_defect_le A R r hr U π B .mul
  calc
    _ = 𝔼 a : Seeds₁ B × Seeds₁ B, c (q,a) := by
      apply Finset.expect_congr rfl
      rintro ⟨a,b⟩ _
      exact (mul_defect A R r hr U π B q a b).symm
    _ ≤ (Fintype.card (Chain r hr) : ℝ) * (𝔼 a, c a) := h
    _ ≤
        (Fintype.card (Chain r hr) : ℝ) * (5 * rootMean A R r hr U π B) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

def commBudget : ℝ := (5 * Fintype.card (Compat r hr) : ℝ) * rootMean A R r hr U π B
def multBudget : ℝ := (5 * Fintype.card (Chain r hr) : ℝ) * rootMean A R r hr U π B

theorem rootMean_nonneg : 0 ≤ rootMean A R r hr U π B :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Rat.cast_nonneg.mpr (seedWeight_pos r hr _ _ _ s).le) (sq_nonneg _)

theorem commBudget_nonneg : 0 ≤ commBudget A R r hr U π B :=
  mul_nonneg (by positivity) (rootMean_nonneg A R r hr U π B)

theorem boundary_one (X : unitary (Matrix D D ℂ)) :
    boundary (1 : Matrix D D ℂ) ‖(1 : Matrix D D ℂ)‖ X = 0 := by
  simp [boundary]

variable [Nonempty D]

theorem full_comm_sq (q : Compat r hr) (a b : V2 A) :
    hsDistance (rootValue A r hr π q.val.1 a * rootValue A r hr π q.val.2 b)
      (rootValue A r hr π q.val.2 b * rootValue A r hr π q.val.1 a) ^ 2 ≤
      256 * commBudget A R r hr U π B := by
  let X := rootValue A r hr π q.val.1
  let Y := rootValue A r hr π q.val.2
  let : Fintype (V2 A) := Fintype.ofEquiv _ B.second.equivFun.symm.toEquiv
  have hb (Z : unitary (Matrix D D ℂ)) :
      boundary (1 : Matrix D D ℂ) ‖(1 : Matrix D D ℂ)‖ Z ≤ 0 :=
    (boundary_one Z).le
  have ht := commutation_two_variables B.second
    (secondRun B) (1/16) (by norm_num) (coeff₂_detects B) (1 : Matrix D D ℂ) one_ne_zero
    X Y 0 0 (fun a => hb _) (fun a => hb _)
    (by intro x y; simp [X, rootValue_add, atCorner]) (by intro x y; simp [Y, rootValue_add, atCorner]) a b
  simp only [atCorner_one_eq] at ht
  norm_num at ht
  have hm := comm_pattern_mean_bound A R r hr U π B q
  rw [← Finset.univ_product_univ, Finset.expect_product] at hm
  change _ ≤ 256 * (𝔼 z : Seeds₂ B, 𝔼 w : Seeds₂ B,
    hsDistance (X (secondRun B z) * Y (secondRun B w))
      (Y (secondRun B w) * X (secondRun B z)) ^ 2) at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hm (by norm_num))

theorem full_mul_sq (q : Chain r hr) (a b : V1 A) :
    hsDistance (rootValue A r hr π (chainLeft r hr q) (firstInclude A a) *
      rootValue A r hr π (chainRight r hr q) (firstInclude A b))
      (rootValue A r hr π (chainOut r hr q) (coefficientProduct 2 2 a b) *
        rootValue A r hr π (chainRight r hr q) (firstInclude A b) *
        rootValue A r hr π (chainLeft r hr q) (firstInclude A a)) ^ 2 ≤
      16 * multBudget A R r hr U π B + 25 * (8 * Real.sqrt (256 * commBudget A R r hr U π B)) := by
  let qL : Compat r hr := ⟨(chainOut r hr q, chainLeft r hr q),
    (chainOut r hr q).property.1.symm, (chainLeft r hr q).property.1⟩
  let qR : Compat r hr := ⟨(chainOut r hr q, chainRight r hr q),
    (chainRight r hr q).property.1.symm, (chainOut r hr q).property.1⟩
  let X := rootValue A r hr π (chainLeft r hr q)
  let Y := rootValue A r hr π (chainRight r hr q)
  let Z := rootValue A r hr π (chainOut r hr q)
  let : Fintype (V1 A) := Fintype.ofEquiv _ (B.first).equivFun.symm.toEquiv
  let : Fintype (V2 A) := Fintype.ofEquiv _ B.second.equivFun.symm.toEquiv
  have hL := comm_pattern_mean_bound A R r hr U π B qL
  have hR := comm_pattern_mean_bound A R r hr U π B qR
  have hM := mul_pattern_mean_bound A R r hr U π B q
  rw [← Finset.univ_product_univ, Finset.expect_product] at hL hR hM
  have hBound (A : unitary (Matrix D D ℂ)) :
      boundary (1 : Matrix D D ℂ) ‖(1 : Matrix D D ℂ)‖ A ≤ 0 := (boundary_one A).le
  have hu := compatible_and_multiplication (B.first)
    B.second (law₁ B).run (secondRun B)
    (law₁ B).detects (coeff₂_detects B) (firstInclude A) (coefficientProduct 2 2)
    (1 : Matrix D D ℂ) one_ne_zero X Y Z (rootValue_add _ _ _ _ _) (rootValue_add _ _ _ _ _)
    (rootValue_add _ _ _ _ _) 0 (commBudget A R r hr U π B) (multBudget A R r hr U π B)
    le_rfl (commBudget_nonneg A R r hr U π B)
    (fun a => hBound _) (fun a => hBound _) (fun a => hBound _)
    (by simp only [cornerComm, atCorner_one_eq]; exact hL)
    (by simp only [cornerComm, atCorner_one_eq]; exact hR)
    (by simp only [cornerMult, atCorner_one_eq]; exact hM)
  simpa only [cornerMult, atCorner_one_eq, mul_zero, add_zero] using hu.2.2 a b

theorem full_rel_sq (a : R) :
    hsDistance (rootValue A r hr π (relPair r hr) (relInclude A R a)) 1 ^ 2 ≤
      20 * rootMean A R r hr U π B := by
  let K := B.rel
  let : Fintype (R) := Fintype.ofEquiv _ K.equivFun.symm.toEquiv
  have h := relator_uniformity K (lawR B).run (1/4) (by norm_num) (lawR B).detects
    (1 : Matrix D D ℂ) one_ne_zero (rootValue A r hr π (relPair r hr) ∘ relInclude A R)
    (by intro x y; simp only [Function.comp_apply, map_add, rootValue_add]) a
  have hconv (X : unitary (Matrix D D ℂ)) : atCorner (1 : Matrix D D ℂ) ((X : Matrix D D ℂ) - 1)
      ‖(1 : Matrix D D ℂ)‖ = hsDistance X 1 := atCorner_one_eq X 1
  simp only [Function.comp_apply,hconv] at h
  rw [show (1/4 : ℝ)⁻¹ = 4 by norm_num] at h
  have hh := mul_le_mul_of_nonneg_left (rel_mean_bound A R r hr U π B) (by norm_num : (0 : ℝ) ≤ 4)
  have hscale (x : ℝ) : 4 * (5 * x) = 20 * x := by ring
  rw [hscale] at hh
  exact h.trans hh

end
end HaltingLCS.NativeQuadraticAnalytic

#print axioms HaltingLCS.NativeQuadraticAnalytic.full_comm_sq
#print axioms HaltingLCS.NativeQuadraticAnalytic.full_mul_sq
#print axioms HaltingLCS.NativeQuadraticAnalytic.full_rel_sq
