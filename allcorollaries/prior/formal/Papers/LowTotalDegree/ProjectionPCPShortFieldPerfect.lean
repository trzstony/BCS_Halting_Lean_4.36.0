module

public import Papers.LowTotalDegree.ProjectionPCPShortPerfect
public import Papers.LowTotalDegree.ProjectionPCPFieldBitCorrectness
public import Papers.LowTotalDegree.ProjectionPCPFieldBitLaw
public import Papers.LowTotalDegree.ProjectionPCPFieldFromFormula
import Mathlib.Tactic

/-! Encode one original perfect pair of field answer functions as
Hadamard words, with one shared witness bit on each clause question. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldPerfect

open Matrix Polynomial
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortPerfect
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldFromFormula
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitClauses ProjectionPCPFieldBitCoefficients
open ProjectionPCPFieldBitCorrectness ProjectionPCPFieldBitLaw
open BCSHalting.RecoveryPuncturedDesign

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (linRead : F →ₗ[Bit] Bit) (sign : Fin ℓ → Fin 3 → Bool)

local notation "I" => (Width k : Name F m ℓ s → Type)
local notation "AQ" => ProjectionPCPFieldSampler.AliceQuestion F m ℓ s
local notation "BQ" => ProjectionPCPFieldSampler.BobQuestion F m ℓ s

def witnessBit (j : Fin ℓ) (P : F[X]) : Bit :=
  (linRead (P.eval (C.innerNodes (0 : Fin 3).succ)) + boolBit (sign j 0)) *
    (linRead (P.eval (C.innerNodes (1 : Fin 3).succ)) + boolBit (sign j 1))

def honestAux (A : AQ → Answer F s) (i : AQ) : Fin (auxCount i) → Bit :=
  match i with
  | .inr (.inr (j, r₀), t, r) => fun _ =>
    witnessBit C linRead sign j (decodeAnswer (A (.inr (.inr (j, r₀), t, r))))
  | .inl _ | .inr (.inl _, _, _) => fun _ => 0

def aliceWord (A : AQ → Answer F s) (i : AQ) : I (.inl i) → Bit :=
  encodePolynomial basis (decodeAnswer (A i)) (honestAux C linRead sign A i)

def vectors (A : AQ → Answer F s) (B : BQ → F) : ∀ i, I i → Bit
  | .inl i => aliceWord basis C linRead sign A i
  | .inr i => basis (B i)

theorem decode_aliceWord (A : AQ → Answer F s) (i : AQ)
    (h : (decodeAnswer (A i)).natDegree ≤ allowedDegree i) :
    decodeAnswer (aliceAnswer basis i (aliceWord basis C linRead sign A i)) =
      decodeAnswer (A i) := by
  let a : Index (allowedDegree i) k (Fin (auxCount i)) → Bit :=
    encodePolynomial basis (decodeAnswer (A i)) (honestAux C linRead sign A i)
  change decodeAnswer (paddedAnswer basis (s := s) a) = decodeAnswer (A i)
  exact (decode_paddedAnswer basis a (allowedDegree_le i)).trans (polynomial_encode basis _ _ h)

theorem equality_word (A : AQ → Answer F s) (B : BQ → F) (r : Draw F m ℓ s)
    (h : (decodeAnswer (A (questions C r).1)).natDegree ≤ allowedDegree (questions C r).1)
    (hEval : (decodeAnswer (A (questions C r).1)).eval (evalAt C r) = B (questions C r).2)
    (v : Point (Width k (right C r)) Bit) :
    honestLegal (vectors basis C linRead sign A B) (.tested (equalityConstraint basis C r v)) := by
  let x := aliceWord basis C linRead sign A (questions C r).1
  let y := basis (B (questions C r).2)
  have he : y = evalMap basis C r x := by
    apply (evalMap_matches basis C r x y).2
    rw [show decodeAnswer (aliceAnswer basis (questions C r).1 x) =
      decodeAnswer (A (questions C r).1) from decode_aliceWord basis C linRead sign A _ h]
    simpa only [bobAnswer, y, LinearEquiv.symm_apply_apply] using hEval
  change x ⬝ᵥ (drawTranspose basis C r v).val = y ⬝ᵥ v.val
  rw [he]
  exact (drawTranspose_eval basis C r x v).symm

variable (hs : 0 < s) (hRead : linRead 1 = 1)

theorem clause_words (A : AQ → Answer F s) (B : BQ → F)
    (j : Fin ℓ) (r₀ : Fin m → F) (t : F) (r : Fin s → F[X])
    (hDeg : (decodeAnswer (A (.inr (.inr (j, r₀), t, r)))).natDegree ≤ 4 * s)
    (hClause : clauseOK C (readBit linRead) sign (.inr (j, r₀))
      (decodeAnswer (A (.inr (.inr (j, r₀), t, r)))) = true) :
    honestLegal (vectors basis C linRead sign A B)
      (.tested (productConstraint basis C linRead hs hRead j r₀ t r (sign j))) ∧
    honestLegal (vectors basis C linRead sign A B)
      (.tested (zeroConstraint basis C linRead hs hRead j r₀ t r (sign j))) := by
  let i : AQ := .inr (.inr (j, r₀), t, r)
  let P := decodeAnswer (A i)
  let x := aliceWord basis C linRead sign A i
  have hMask (l : Fin 3) : x ⬝ᵥ (literalMask basis C linRead hs hRead l).val =
      linRead (P.eval (C.innerNodes l.succ)) := by
    have h := clauseMask_evaluates basis C linRead hs hRead j r₀ t r x l
    rwa [decode_aliceWord basis C linRead sign A i hDeg] at h
  have hW : x ⬝ᵥ (witnessMask s k).val = witnessBit C linRead sign j P :=
    witnessMask_evaluates j r₀ t r x
  constructor
  · change x ⬝ᵥ (witnessMask s k).val =
      (x ⬝ᵥ (literalMask basis C linRead hs hRead 0).val + boolBit (sign j 0)) *
        (x ⬝ᵥ (literalMask basis C linRead hs hRead 1).val + boolBit (sign j 1))
    rw [hW, hMask 0, hMask 1]
    rfl
  · change (x ⬝ᵥ (witnessMask s k).val) *
      (x ⬝ᵥ (literalMask basis C linRead hs hRead 2).val + boolBit (sign j 2)) = 0
    rw [hW, hMask 2]
    obtain ⟨w, hw, h⟩ := (clause_equations_match C linRead j r₀ sign P).1 hClause
    change w = witnessBit C linRead sign j P at hw
    rwa [hw] at h

theorem honest_short_words (h : Perfect C s (readBit linRead) sign) :
    ∃ x : ∀ i, I i → Bit,
      (∀ r v, honestLegal x (.tested (equalityConstraint basis C r v))) ∧
      ∀ r p z, clausePair basis C linRead hs hRead sign r = some (p, z) →
        honestLegal x (.tested p) ∧ honestLegal x (.tested z) := by
  obtain ⟨A, B, h₁, h₂, h₃⟩ := h
  refine ⟨vectors basis C linRead sign A B, ?_, ?_⟩
  · intro r v
    cases r with
    | line j l t =>
      let d : Draw F m ℓ s := .line j l t
      have ht : lineAccept (A (questions C d).1) t (B (questions C d).2) = true := h₁ j l t
      have h : (decodeAnswer (A (questions C d).1)).natDegree ≤ s ∧
          (decodeAnswer (A (questions C d).1)).eval t = B (questions C d).2 :=
        of_decide_eq_true ht
      exact equality_word basis C linRead sign A B d h.1 h.2 v
    | inner j t w u =>
      have h := (curveAccept_iff C (readBit linRead) sign j _ _ _).1 (h₂ j t w u)
      exact equality_word basis C linRead sign A B (.inner j t w u) h.1 h.2.1 v
    | outer j t w =>
      have h := (curveAccept_iff C (readBit linRead) sign j _ _ _).1 (h₃ j t w)
      exact equality_word basis C linRead sign A B (.outer j t w) h.1 h.2.1 v
  · intro r p z hz
    cases r with
    | line j l t => cases hz
    | inner j t w u =>
      cases j with
      | inl l => cases hz
      | inr jw =>
        obtain ⟨j, r₀⟩ := jw
        cases hz
        have h := (curveAccept_iff C (readBit linRead) sign (.inr (j, r₀)) _ _ _).1
          (h₂ (.inr (j, r₀)) t w u)
        exact clause_words basis C linRead sign hs hRead A B j r₀ t _
          h.1 h.2.2
    | outer j t w =>
      cases j with
      | inl l => cases hz
      | inr jw =>
        obtain ⟨j, r₀⟩ := jw
        cases hz
        have h := (curveAccept_iff C (readBit linRead) sign (.inr (j, r₀)) _ _ _).1
          (h₃ (.inr (j, r₀)) t w)
        exact clause_words basis C linRead sign hs hRead A B j r₀ t _
          h.1 h.2.2

end Papers.LowTotalDegree.ProjectionPCPShortFieldPerfect
