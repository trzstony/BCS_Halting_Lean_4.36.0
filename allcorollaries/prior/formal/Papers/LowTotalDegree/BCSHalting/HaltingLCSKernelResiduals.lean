module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
public import Mathlib.Algebra.MvPolynomial.Monad
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelProximity
import Mathlib.Tactic

/-! Arithmetization of the actual partial checks: constant-coordinate
substitutions preserve total degree and the residuals are of degree
at most twice the table bound. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset MvPolynomial
open scoped BigOperators

variable {F A U H : Type} [Field F] [Fintype A] {m : ℕ}

theorem totalDegree_bind_affine (f : H → MvPolynomial U F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial H F) :
    (bind₁ f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ a.support, ((f i) ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i := by
      refine sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a i) (hf i)
    _ ≤ P.totalDegree := le_totalDegree ha

/-- Evaluate a list of slot-polynomials in the paper's three residuals. -/
def residualPolynomial (coef : MvPolynomial U F)
    (S : PartialSlot A m → MvPolynomial U F) : Residual m → MvPolynomial U F
  | .inl _ => S (.inr (.inl 0)) - coef * S (.inl ())
  | .inr (.inl _) => S (.inr (.inl (Fin.last m)))
  | .inr (.inr t) => S (.inr (.inl t.succ)) - ∑ a : A, S (.inr (.inr (t,a)))

private theorem sub_degree_le {s t : MvPolynomial U F} {d : ℕ}
    (hs : s.totalDegree ≤ d) (ht : t.totalDegree ≤ d) : (s - t).totalDegree ≤ d := by
  rw [sub_eq_add_neg, show -t = (-1 : MvPolynomial U F) * t by ring]
  refine (totalDegree_add _ _).trans (max_le hs ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [show (-1 : MvPolynomial U F) = C (-1) by simp, totalDegree_C, zero_add]
  exact ht

theorem residual_degree {d : ℕ} (coef : MvPolynomial U F)
    (hc : coef.totalDegree ≤ d) (S : PartialSlot A m → MvPolynomial U F)
    (hS : ∀ s, (S s).totalDegree ≤ d) (r : Residual m) :
    (residualPolynomial coef S r).totalDegree ≤ 2 * d := by
  rcases r with _ | _ | t
  · apply sub_degree_le ((hS _).trans (by omega))
    exact (totalDegree_mul _ _).trans (by have h := hS (.inl ()); omega)
  · exact (hS _).trans (by omega)
  · apply sub_degree_le ((hS _).trans (by omega))
    apply totalDegree_finsetSum_le
    intro a _
    exact (hS _).trans (by omega)

def leftVars (m : ℕ) : Fin m → MvPolynomial (Fin (m + m)) F :=
  fun i => X (i.castAdd m)

def rightVars (m : ℕ) : Fin m → MvPolynomial (Fin (m + m)) F :=
  fun j => X (j.natAdd m)

def taggedVars (tag : F) (i j : Fin m → MvPolynomial (Fin (m + m)) F) :
    Fin ((m + m) + 1) → MvPolynomial (Fin (m + m)) F :=
  Fin.cons (C tag) (Fin.addCases i j)

def partialVars (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F) :
    PartialSlot A m → Fin ((m + m) + 1) → MvPolynomial (Fin (m + m)) F
  | .inl _ => taggedVars gammaX 0 (rightVars m)
  | .inr (.inl t) => taggedVars (gamma t) (leftVars m) (rightVars m)
  | .inr (.inr (t,a)) => taggedVars (gamma t.castSucc) (leftVars m)
      (Function.update (rightVars m) t (C (e a)))

omit [Fintype A] in
theorem partialVars_linear (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F)
    (s : PartialSlot A m) (i : Fin ((m + m) + 1)) :
    (partialVars e gammaX gamma s i).totalDegree ≤ 1 := by
  have ht (tag : F) (u v : Fin m → MvPolynomial (Fin (m + m)) F)
      (hu : ∀ a, (u a).totalDegree ≤ 1) (hv : ∀ a, (v a).totalDegree ≤ 1) :
      (taggedVars tag u v i).totalDegree ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [taggedVars]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa [taggedVars] using hu k
      · simpa [-Fin.natAdd_eq_addNat, Fin.addCases_right, taggedVars] using hv k
  rcases s with _ | t | ⟨t,a⟩
  · exact ht _ _ _ (by simp) (by simp [rightVars])
  · exact ht _ _ _ (by simp [leftVars]) (by simp [rightVars])
  · apply ht _ _ _ (by simp [leftVars])
    intro k
    by_cases h : k = t
    · subst k
      simp
    · simp [Function.update_of_ne h, rightVars]

omit [Fintype A] in
theorem partialVars_eval (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F)
    (s : PartialSlot A m) (z : Fin (m + m) → F) :
    (fun i => eval z (partialVars e gammaX gamma s i)) =
      partialPoints e gammaX gamma (fun i => z (i.castAdd m)) (fun j => z (j.natAdd m)) s := by
  have ht (tag : F) (u v : Fin m → MvPolynomial (Fin (m + m)) F) :
      (fun i => eval z (taggedVars tag u v i)) =
        tagged tag (fun x => eval z (u x)) (fun y => eval z (v y)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [taggedVars, tagged]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [-Fin.natAdd_eq_addNat, Fin.addCases_right, taggedVars, tagged]
  rcases s with _ | t | ⟨t,a⟩
  · simp [partialVars, partialPoints, ht, rightVars]
    rfl
  · simp [partialVars, partialPoints, ht, leftVars, rightVars]
  · simp only [partialVars, partialPoints, ht, leftVars, eval_X]
    congr 1
    funext j
    by_cases h : j = t
    · subst j
      simp
    · simp [Function.update_of_ne h, rightVars]

def checkedResidual (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F)
    (coef : MvPolynomial (Fin (m + m)) F)
    (Q : MvPolynomial (Fin ((m + m) + 1)) F) (r : Residual m) :
    MvPolynomial (Fin (m + m)) F :=
  residualPolynomial coef (fun s => bind₁ (partialVars e gammaX gamma s) Q) r

theorem checkedResidual_degree {d : ℕ} (e : A → F) (gammaX : F)
    (gamma : Fin (m + 1) → F)
    (coef : MvPolynomial (Fin (m + m)) F) (hcoef : coef.totalDegree ≤ d)
    (Q : MvPolynomial (Fin ((m + m) + 1)) F) (hQ : Q.totalDegree ≤ d)
    (r : Residual m) : (checkedResidual e gammaX gamma coef Q r).totalDegree ≤ 2 * d :=
  residual_degree coef hcoef _ (fun s =>
    (totalDegree_bind_affine _ (partialVars_linear e gammaX gamma s) Q).trans hQ) r

variable [Algebra CVY.Bit F]

/-- Global nonzero identities are precisely arithmetizations of failed
node checks in the actual partial branch. -/
theorem checkedResidual_eval (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F)
    (coef : MvPolynomial (Fin (m + m)) F) (Q : MvPolynomial (Fin ((m + m) + 1)) F)
    (z : Fin (m + m) → F) :
    (∀ r, eval z (checkedResidual e gammaX gamma coef Q r) = 0) ↔
      (fun s => eval (partialPoints e gammaX gamma
        (fun i => z (i.castAdd m)) (fun j => z (j.natAdd m)) s) Q) ∈
          partialSpace (eval z coef) := by
  have he (s : PartialSlot A m) :
      eval z (bind₁ (partialVars e gammaX gamma s) Q) =
        eval (partialPoints e gammaX gamma
          (fun i => z (i.castAdd m)) (fun j => z (j.natAdd m)) s) Q := by
    change eval₂Hom (RingHom.id F) z (bind₁ (partialVars e gammaX gamma s) Q) = _
    rw [eval₂Hom_bind₁]
    exact congrArg (fun f => eval f Q) (partialVars_eval e gammaX gamma s z)
  rw [partialSpace_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, fun t => ?_⟩
    · simpa [checkedResidual, residualPolynomial, he, sub_eq_zero] using h (.inl ())
    · simpa [checkedResidual, residualPolynomial, he] using h (.inr (.inl ()))
    · simpa [checkedResidual, residualPolynomial, he, sub_eq_zero] using h (.inr (.inr t))
  · rintro ⟨h0, hm, ht⟩ (u | u | t)
    · simpa [checkedResidual, residualPolynomial, he, sub_eq_zero] using h0
    · simpa [checkedResidual, residualPolynomial, he] using hm
    · simpa [checkedResidual, residualPolynomial, he, sub_eq_zero] using ht t

section Detection

open HaltingLCSKernelCurveCorrection HaltingLCSKernelProximity

variable {B : Type} [Fintype B] [Nonempty B] [Fintype F] [DecidableEq F] {p d : ℕ}

def indexedPartial (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F)
    (order : Fin p ≃ PartialSlot A m) (z : Fin (m + m) → F) (s : Fin p) :
    Pt F ((m + m) + 1) :=
  partialPoints e gammaX gamma (fun i => z (i.castAdd m)) (fun j => z (j.natAdd m)) (order s)

/-- A nonzero residual forces mean raw partial-branch loss plus exact
global table repair cost of at least one eighth. The application chooses
the candidate to be a nearest legal curve word at each full draw. -/
theorem nonzero_residual_cost (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F)
    (order : Fin p ≃ PartialSlot A m)
    (nodes : Fin p → F) (hn : Function.Injective nodes) (hroom : p < Fintype.card F)
    (hd : 2 * (d * p) ≤ Fintype.card F - p) (hq : 4 * d ≤ Fintype.card F)
    (coef : MvPolynomial (Fin (m + m)) F) (hcoef : coef.totalDegree ≤ d)
    (Q : MvPolynomial (Fin ((m + m) + 1)) F) (hQ : Q.totalDegree ≤ d)
    (raw : Pt F ((m + m) + 1) → B → Bool) (enc : F → B → Bool)
    (he : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    (candidate : Pt F (m + m) → Pt F ((m + m) + 1) → Polynomial F)
    (hdegree : ∀ z w, (candidate z w).natDegree ≤ d * p)
    (hlegal : ∀ z w,
      (fun s => (candidate z w).eval (nodes (order.symm s))) ∈ partialSpace (eval z coef))
    (r : Residual m) (hr : checkedResidual e gammaX gamma coef Q r ≠ 0) :
    1 / 8 ≤
      (𝔼 z : Pt F (m + m), 𝔼 w : Pt F ((m + m) + 1),
        relDist (read nodes (indexedPartial e gammaX gamma order z) w raw)
          (proofWord nodes enc (candidate z w))) +
      (𝔼 z : Pt F ((m + m) + 1), relDist (raw z) (enc (eval z Q))) := by
  let points := indexedPartial e gammaX gamma order
  let legal (z : Pt F (m + m)) (a : Fin p → F) := (a ∘ order.symm) ∈ partialSpace (eval z coef)
  let bad (z : Pt F (m + m)) := eval z (checkedResidual e gammaX gamma coef Q r) ≠ 0
  let _ : DecidablePred bad := fun z =>
    inferInstanceAs (Decidable (eval z (checkedResidual e gammaX gamma coef Q r) ≠ 0))
  have hbad (z : Pt F (m + m)) (h : bad z) : ¬legal z (fun a => eval (points z a) Q) := by
    intro hh
    apply h
    have eq : ((fun a => eval (points z a) Q) ∘ order.symm) =
        fun s => eval (partialPoints e gammaX gamma
          (fun i => z (i.castAdd m)) (fun j => z (j.natAdd m)) s) Q := by
      funext a
      simp [points, indexedPartial]
    rw [show legal z (fun a => eval (points z a) Q) =
      (((fun a => eval (points z a) Q) ∘ order.symm) ∈ partialSpace (eval z coef)) from rfl,
      eq] at hh
    exact (checkedResidual_eval e gammaX gamma coef Q z).mpr hh r
  have hf := failed_fraction_le nodes hn hroom points raw enc he hd Q hQ candidate hdegree
    legal hlegal bad hbad
  have hf' := polynomial_detection _ hr (checkedResidual_degree e gammaX gamma coef hcoef Q hQ r) hq
  have eq : (𝔼 z : Pt F (m + m), if bad z then (1 / 4 : ℝ) else 0) =
      (1 / 4) * (𝔼 z : Pt F (m + m), if bad z then (1 : ℝ) else 0) := by
    rw [mul_expect]
    exact expect_congr rfl (fun z _ => by split <;> norm_num)
  rw [eq] at hf
  exact (show 1 / 8 ≤ (1 / 4) *
      (𝔼 z : Pt F (m + m), if bad z then (1 : ℝ) else 0) by
    change 1 / 2 ≤ (𝔼 z : Pt F (m + m), if bad z then (1 : ℝ) else 0) at hf'
    linarith only [hf']).trans hf

end Detection

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
