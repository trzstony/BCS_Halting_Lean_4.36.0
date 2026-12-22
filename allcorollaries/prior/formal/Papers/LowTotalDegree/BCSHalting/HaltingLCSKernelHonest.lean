module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelHonestTags
import Mathlib.Tactic

/-! The fixed honest linear map. Its evaluations satisfy all specified
partial-sum identities and agree with every designated input bit. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset MvPolynomial CVY
open scoped BigOperators

variable {F I J : Type} [Field F] [Algebra Bit F] [Fintype I] [Fintype J] {h m : ℕ}

abbrev HonestTag (m : ℕ) := Unit ⊕ Fin (m + 1)

def honestDegree (h m : ℕ) := 3 * m * (h - 1) + m + 1

def inputPolyLift (e : Fin h → F) (col : J ↪ Grid h m) :
    (J → Bit) →ₗ[Bit] RowCol F m :=
  ((rename (gridRight m)).toLinearMap.restrictScalars Bit).comp (paddedInputPoly e col)

def honestCoef (e : Fin h → F) (row : I ↪ Grid h m) (col : J ↪ Grid h m)
    (M : I → J → Bit) : RowCol F m :=
  matrixInterpolate e (paddedMatrix row col M)

def initialPoly (e : Fin h → F) (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit) :
    (J → Bit) →ₗ[Bit] RowCol F m :=
  ((LinearMap.mulLeft F (honestCoef e row col M)).restrictScalars Bit).comp (inputPolyLift e col)

def honestSliceLinear (e : Fin h → F) (row : I ↪ Grid h m) (col : J ↪ Grid h m)
    (M : I → J → Bit) : (J → Bit) →ₗ[Bit] (HonestTag m → RowCol F m) :=
  LinearMap.pi fun t =>
    match t with
    | .inl _ => inputPolyLift e col
    | .inr s => ((partialLinear e s.val).restrictScalars Bit).comp (initialPoly e row col M)

def honestPolynomial (e : Fin h → F) (gamma : HonestTag m → F)
    (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit) :
    (J → Bit) →ₗ[Bit] TaggedPoly F m :=
  ((tagLinear gamma).restrictScalars Bit).comp (honestSliceLinear e row col M)

theorem inputPolyLift_degree (e : Fin h → F) (col : J ↪ Grid h m) (x : J → Bit) :
    (inputPolyLift e col x).totalDegree ≤ m * (h - 1) :=
  (totalDegree_rename_le _ _).trans (paddedInputPoly_degree e col x)

theorem initialPoly_degree (e : Fin h → F)
    (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit) (x : J → Bit) :
    (initialPoly e row col M x).totalDegree ≤ 3 * m * (h - 1) := by
  change (honestCoef e row col M * inputPolyLift e col x).totalDegree ≤ _
  have hm := matrixInterpolate_degree e (paddedMatrix (F := F) row col M)
  have hx := inputPolyLift_degree e col x
  refine (totalDegree_mul _ _).trans ?_
  unfold honestCoef
  rw [show 3 * m * (h - 1) = 2 * m * (h - 1) + m * (h - 1) by ring]
  exact Nat.add_le_add hm hx

theorem honestPolynomial_degree (e : Fin h → F) (gamma : HonestTag m → F)
    (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit) (x : J → Bit) :
    (honestPolynomial e gamma row col M x).totalDegree ≤ honestDegree h m := by
  have hs (t : HonestTag m) :
      (honestSliceLinear e row col M x t).totalDegree ≤ 3 * m * (h - 1) := by
    cases t with
    | inl r =>
      refine (inputPolyLift_degree e col x).trans ?_
      rw [show 3 * m * (h - 1) = 2 * m * (h - 1) + m * (h - 1) by ring]
      exact Nat.le_add_left _ _
    | inr s => exact partialLinear_degree e _ (initialPoly_degree e row col M x) s.val
  have hTag := tagLinear_degree gamma (honestSliceLinear e row col M x) hs
  change (tagLinear gamma (honestSliceLinear e row col M x)).totalDegree ≤ _
  exact hTag.trans (by simp [HonestTag, honestDegree]; omega)

theorem honestPolynomial_input (e : Fin h → F) (gamma : HonestTag m → F)
    (hg : Function.Injective gamma)
    (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit) (x : J → Bit) (j : Pt F m) :
    eval (tagged (gamma (.inl ())) 0 j) (honestPolynomial e gamma row col M x) =
      eval j (paddedInputPoly e col x) := by
  change eval (tagged (gamma (.inl ())) 0 j) (tagLinear gamma (honestSliceLinear e row col M x)) = _
  rw [eval_tagLinear gamma hg]
  exact eval_gridRight _ j _

theorem honestPolynomial_partial (e : Fin h → F) (gamma : HonestTag m → F)
    (hg : Function.Injective gamma)
    (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit) (x : J → Bit)
    (t : Fin (m + 1)) (i j : Pt F m) :
    eval (tagged (gamma (.inr t)) i j) (honestPolynomial e gamma row col M x) =
      eval (Fin.addCases i j) (partialLinear e t.val (initialPoly e row col M x)) := by
  change eval (tagged (gamma (.inr t)) i j) (tagLinear gamma (honestSliceLinear e row col M x)) = _
  exact eval_tagLinear gamma hg _ (.inr t) i j

theorem honestPolynomial_link (e : Fin h → F) (he : Function.Injective e)
    (gamma : HonestTag m → F) (hg : Function.Injective gamma)
    (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit)
    (lambda : F →ₗ[Bit] Bit) (hl : lambda 1 = 1) (x : J → Bit) (a : J) :
    lambda (eval (tagged (gamma (.inl ())) 0 (e ∘ col a)) (honestPolynomial e gamma row col M x)) =
      x a := by
  rw [honestPolynomial_input e gamma hg, eval_paddedInputPoly e he, paddedInput_at]
  have heq : algebraMap Bit F (x a) = x a • (1 : F) := by
    simp [Algebra.smul_def]
  rw [heq, map_smul, hl, smul_eq_mul, mul_one]

theorem honestPolynomial_checks (e : Fin h → F) (he : Function.Injective e)
    (gamma : HonestTag m → F) (hg : Function.Injective gamma)
    (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit)
    (x : J → Bit) (hx : ∀ i, ∑ j, M i j * x j = 0) (i j : Pt F m) :
    (fun s => eval (partialPoints e (gamma (.inl ())) (gamma ∘ Sum.inr) i j s)
      (honestPolynomial e gamma row col M x)) ∈
      partialSpace (eval (Fin.addCases i j) (honestCoef e row col M)) := by
  rw [partialSpace_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [partialPoints, Function.comp_apply, honestPolynomial_input e gamma hg,
      honestPolynomial_partial e gamma hg, Fin.val_zero, partialLinear, LinearMap.id_apply]
    change eval (Fin.addCases i j) (honestCoef e row col M * inputPolyLift e col x) = _
    rw [map_mul]
    congr 1
    exact eval_gridRight i j _
  · simp only [partialPoints, Function.comp_apply, honestPolynomial_partial e gamma hg, Fin.val_last]
    rw [eval_partialLinear_final]
    change ∑ b : Grid h m, eval (Fin.addCases i (e ∘ b))
      (honestCoef e row col M * inputPolyLift e col x) = 0
    simp only [map_mul, inputPolyLift, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      AlgHom.toLinearMap_apply, eval_gridRight]
    exact terminal_grid_zero e he row col M x hx i
  · intro t
    simp only [partialPoints, Function.comp_apply, honestPolynomial_partial e gamma hg,
      Fin.val_succ, Fin.val_castSucc]
    exact eval_partialLinear_step e t _ i j

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
