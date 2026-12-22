module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitLaw
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-! Exact correspondence of the bit relation with the original line
and curve acceptance tests, plus existence of the binary basis. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitCorrectness

open Polynomial
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitClauses ProjectionPCPFieldBitCoefficients ProjectionPCPFieldBitDual
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting LocalVerifierSampler
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [Algebra Bit F]

def fieldBitBasis : F ≃ₗ[Bit] (Fin (Module.finrank Bit F) → Bit) :=
  let _ : Module.Finite Bit F := Module.Finite.of_finite
  (Module.finBasis Bit F).equivFun

theorem fieldCard_eq_two_pow : Fintype.card F = 2 ^ Module.finrank Bit F := by
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    Fintype.card_congr (fieldBitBasis (F := F)).toEquiv

theorem fieldBitWidth_ge (hq : 4 < Fintype.card F) : 2 ≤ Module.finrank Bit F := by
  rw [fieldCard_eq_two_pow] at hq
  by_contra! h
  have hr : Module.finrank Bit F = 0 ∨ Module.finrank Bit F = 1 := by omega
  rcases hr with hr | hr <;> norm_num [hr] at hq

variable [DecidableEq F] {m ℓ q s k : ℕ} (basis : F ≃ₗ[Bit] (Fin k → Bit))
  (C : Config F m ℓ q)

theorem lineAccept_iff_bitRelation (j : Job F m ℓ) (l : Line F s) (t : F)
    (a : Width k (left C (.line j l t)) → Bit) (b : Width k (right C (.line j l t)) → Bit) :
    lineAccept (aliceAnswer basis (questions C (.line j l t)).1 a) t
      (bobAnswer basis (questions C (.line j l t)).2 b) = true ↔
      b = evalMap basis C (.line j l t) a := by
  have hd := aliceAnswer_legal basis (questions C (.line j l t)).1 a
  change _ ≤ s at hd
  rw [lineAccept, decide_eq_true_eq, and_iff_right hd]
  exact (evalMap_matches basis C (.line j l t) a b).symm

theorem innerAccept_iff_bitRelation (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (t : F) (w : Fin s → F) (u : F)
    (a : Width k (left C (.inner j t w u)) → Bit) (b : Width k (right C (.inner j t w u)) → Bit) :
    innerAccept C read sign j (aliceAnswer basis (questions C (.inner j t w u)).1 a) u
      (bobAnswer basis (questions C (.inner j t w u)).2 b) = true ↔
      b = evalMap basis C (.inner j t w u) a ∧
        clauseOK C read sign j (decodeAnswer (aliceAnswer basis (questions C (.inner j t w u)).1 a))
          = true := by
  have hd := aliceAnswer_legal basis (questions C (.inner j t w u)).1 a
  change _ ≤ innerCount j * s at hd
  rw [innerAccept, curveAccept_iff, and_iff_right hd]
  rw [evalMap_matches basis C (.inner j t w u)]
  rfl

theorem outerAccept_iff_bitRelation (read : F → Bool) (sign : Fin ℓ → Fin 3 → Bool)
    (j : Job F m ℓ) (t : F) (w : Fin s → F)
    (a : Width k (left C (.outer j t w)) → Bit) (b : Width k (right C (.outer j t w)) → Bit) :
    outerAccept C read sign j (aliceAnswer basis (questions C (.outer j t w)).1 a)
      (bobAnswer basis (questions C (.outer j t w)).2 b) = true ↔
      b = evalMap basis C (.outer j t w) a ∧
        clauseOK C read sign j (decodeAnswer (aliceAnswer basis (questions C (.outer j t w)).1 a))
          = true := by
  have hd := aliceAnswer_legal basis (questions C (.outer j t w)).1 a
  change _ ≤ innerCount j * s at hd
  rw [outerAccept, curveAccept_iff, and_iff_right hd]
  rw [evalMap_matches basis C (.outer j t w)]
  rfl

theorem clauseMask_evaluates (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1)
    (j : Fin ℓ) (r₀ : Fin m → F) (t : F) (r : Fin s → F[X])
    (a : Width k (clauseName j r₀ t r) → Bit) (i : Fin 3) :
    a ⬝ᵥ (literalMask basis C read hs hRead i).val =
      read ((decodeAnswer (aliceAnswer basis (.inr (.inr (j, r₀), t, r)) a)).eval
        (C.innerNodes i.succ)) := by
  rw [aliceAnswer, decode_paddedAnswer basis a (by rfl)]
  let a' : ProjectionPCPFieldBitCoefficients.Index (4 * s) k (Fin 1) → Bit := a
  calc
    _ = nodeForm basis C read i a' := (eval_formMask _ a').symm
    _ = _ := congrArg read (fieldEval_eq basis (C.innerNodes i.succ) a')

omit [Algebra Bit F] in
theorem witnessMask_evaluates (j : Fin ℓ) (r₀ : Fin m → F) (t : F) (r : Fin s → F[X])
    (a : Width k (clauseName j r₀ t r) → Bit) :
    a ⬝ᵥ (witnessMask s k).val =
      a ((Sum.inr (0 : Fin 1)) : ProjectionPCPFieldBitCoefficients.Index (4 * s) k (Fin 1)) :=
  (eval_formMask witnessForm
    (a : ProjectionPCPFieldBitCoefficients.Index (4 * s) k (Fin 1) → Bit)).symm

end Papers.LowTotalDegree.ProjectionPCPFieldBitCorrectness

