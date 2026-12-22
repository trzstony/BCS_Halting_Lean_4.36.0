module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitDual
public import Papers.LowTotalDegree.ProjectionPCPFieldBitCoefficients
public import Papers.LowTotalDegree.ProjectionPCPShortVerifier
import Mathlib.Tactic

/-! The preceding verifier's exact hidden draws and name-dependent bit
answers. The original questions are unchanged and no sampled evaluation
parameter or branch is added to Bob's question. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitDraw

open Polynomial ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFieldBitCoefficients ProjectionPCPFieldBitDual
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting LocalVerifierSampler RecoveryPuncturedDesign

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s k : ℕ}

abbrev Name (F : Type) [Field F] [Fintype F] [DecidableEq F] (m ℓ s : ℕ) :=
  ProjectionPCPFieldSampler.AliceQuestion F m ℓ s ⊕ BobQuestion F m ℓ s

local notation "CoeffIndex" => ProjectionPCPFieldBitCoefficients.Index
local notation "AQuestion" => ProjectionPCPFieldSampler.AliceQuestion F m ℓ s
local notation "BQuestion" => BobQuestion F m ℓ s

def allowedDegree : AQuestion → ℕ
  | .inl _ => s
  | .inr (j, _, _) => innerCount j * s

def auxCount : AQuestion → ℕ
  | .inr (.inr _, _, _) => 1
  | _ => 0

theorem allowedDegree_le (i : AQuestion) : allowedDegree i ≤ 4 * s := by
  rcases i with _ | ⟨j, _, _⟩
  · exact Nat.le_mul_of_pos_left s (by decide)
  · cases j <;> simp only [allowedDegree, innerCount, one_mul] <;> omega

def Width (k : ℕ) : Name F m ℓ s → Type
  | .inl i => CoeffIndex (allowedDegree i) k (Fin (auxCount i))
  | .inr _ => Fin k

instance widthFintype (i : Name F m ℓ s) : Fintype (Width k i) := by
  cases i
  · exact inferInstanceAs (Fintype (CoeffIndex _ k (Fin _)))
  · exact inferInstanceAs (Fintype (Fin k))

instance widthDecidableEq (i : Name F m ℓ s) : DecidableEq (Width k i) := by
  cases i
  · exact inferInstanceAs (DecidableEq (CoeffIndex _ k (Fin _)))
  · exact inferInstanceAs (DecidableEq (Fin k))

theorem width_card (i : AQuestion) :
    Fintype.card (Width k (.inl i)) = (allowedDegree i + 1) * k + auxCount i := by
  change Fintype.card ((Fin (allowedDegree i + 1) × Fin k) ⊕ Fin (auxCount i)) = _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem width_card_ge (hk : 2 ≤ k) (i : Name F m ℓ s) : 2 ≤ Fintype.card (Width k i) := by
  cases i with
  | inl i =>
    rw [width_card, Nat.add_mul, one_mul]
    omega
  | inr i =>
    change 2 ≤ Fintype.card (Fin k)
    rwa [Fintype.card_fin]

variable [Algebra Bit F] (basis : F ≃ₗ[Bit] (Fin k → Bit))

def aliceAnswer (i : AQuestion) (a : Width k (.inl i) → Bit) : Answer F s :=
  paddedAnswer basis a

theorem aliceAnswer_legal (i : AQuestion) (a : Width k (.inl i) → Bit) :
    (decodeAnswer (aliceAnswer basis i a)).natDegree ≤ allowedDegree i := by
  rw [aliceAnswer, decode_paddedAnswer basis a (allowedDegree_le i)]
  exact polynomial_degree basis a

def bobAnswer (i : BQuestion) (b : Width k (.inr i) → Bit) : F := basis.symm b

theorem exists_aliceAnswer (i : AQuestion) (P : F[X]) (hP : P.natDegree ≤ allowedDegree i)
    (w : Fin (auxCount i) → Bit) :
    ∃ a : Width k (.inl i) → Bit,
      decodeAnswer (aliceAnswer basis i a) = P ∧ ∀ t, a (.inr t) = w t := by
  refine ⟨encodePolynomial basis P w, ?_, fun _ => rfl⟩
  change decodeAnswer (paddedAnswer basis (s := s)
    (encodePolynomial (d := allowedDegree i) basis P w)) = P
  rw [decode_paddedAnswer basis _ (allowedDegree_le i), polynomial_encode _ _ _ hP]

inductive Draw (F : Type) [Field F] [Fintype F] [DecidableEq F] (m ℓ s : ℕ)
  | line (j : Job F m ℓ) (l : Line F s) (t : F)
  | inner (j : Job F m ℓ) (t : F) (w : Fin s → F) (u : F)
  | outer (j : Job F m ℓ) (t : F) (w : Fin s → F)

variable (C : Config F m ℓ q)

def questions : Draw F m ℓ s → AQuestion × BQuestion
  | .line j l t => lineQuestions j l (CanonicalVerifierLines.point C.labels l t)
  | .inner j t w u => innerQuestions C j t w u
  | .outer j t w => outerQuestions C j t w

def evalAt : Draw F m ℓ s → F
  | .line _ _ t => t
  | .inner _ _ _ u => u
  | .outer _ _ _ => C.innerNodes 0

def average (f : Draw F m ℓ s → ℝ) : ℝ :=
  fieldAverage C (fun j l t => f (.line j l t)) (fun j t w u => f (.inner j t w u))
    (fun j t w => f (.outer j t w))

omit [Algebra Bit F] in
theorem inner_outer_alice_name (j : Job F m ℓ) (t : F) (w : Fin s → F) (u : F) :
    (questions C (.inner j t w u)).1 = (questions C (.outer j t w)).1 := rfl

def left (r : Draw F m ℓ s) : Name F m ℓ s := .inl (questions C r).1
def right (r : Draw F m ℓ s) : Name F m ℓ s := .inr (questions C r).2

def evalMap (r : Draw F m ℓ s) : (Width k (left C r) → Bit) →ₗ[Bit]
    (Width k (right C r) → Bit) :=
  binaryEval basis (evalAt C r)

theorem evalMap_surjective (r : Draw F m ℓ s) : Function.Surjective (evalMap basis C r) :=
  binaryEval_surjective basis (evalAt C r)

def drawTranspose (r : Draw F m ℓ s) (v : Point (Width k (right C r)) Bit) :
    Point (Width k (left C r)) Bit :=
  transposePoint (evalMap basis C r) (evalMap_surjective basis C r) v

theorem drawTranspose_eval (r : Draw F m ℓ s) (a : Width k (left C r) → Bit)
    (v : Point (Width k (right C r)) Bit) :
    (evalMap basis C r a) ⬝ᵥ v.val = a ⬝ᵥ (drawTranspose basis C r v).val :=
  eval_transposePoint _ _ _ _

theorem evalMap_matches (r : Draw F m ℓ s) (a : Width k (left C r) → Bit)
    (b : Width k (right C r) → Bit) :
    b = evalMap basis C r a ↔
      (decodeAnswer (aliceAnswer basis (questions C r).1 a)).eval (evalAt C r) =
        bobAnswer basis (questions C r).2 b :=
  binaryEval_equal_iff basis _ _ _ (allowedDegree_le _)

theorem pairSlots_injective {T : Type} {x y : T} (h : x ≠ y) :
    Function.Injective (![x, y] : Fin 2 → T) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

def equalityConstraint (r : Draw F m ℓ s) (v : Point (Width k (right C r)) Bit) :
    Constraint (Width k : Name F m ℓ s → Type) where
  kind := .equality
  position := ⟨![⟨left C r, drawTranspose basis C r v⟩, ⟨right C r, v⟩],
    pairSlots_injective (fun h => by
      have hh := congrArg Sigma.fst h
      cases hh)⟩

end Papers.LowTotalDegree.ProjectionPCPFieldBitDraw

