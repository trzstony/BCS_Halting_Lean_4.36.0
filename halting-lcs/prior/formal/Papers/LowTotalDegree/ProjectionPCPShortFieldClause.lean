module

public import Papers.LowTotalDegree.ProjectionPCPShortFieldRecovery
public import Papers.LowTotalDegree.ProjectionPCPShortClauseTransfer
public import Papers.LowTotalDegree.ProjectionPCPShortTestedBudget
public import Papers.LowTotalDegree.ProjectionPCPFieldBitLaw
import Mathlib.Tactic

/-! Decode the original clause predicate using the same two rows and
the same Alice question as the bit verifier. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldClause

open Matrix Finset Cslib.Quantum Polynomial
open BCSHalting BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortDecodedBudget
open ProjectionPCPShortWordReadout ProjectionPCPShortClauseTransfer
open ProjectionPCPShortTestedBudget ProjectionPCPShortSlots
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitClauses ProjectionPCPFieldBitCorrectness ProjectionPCPFieldBitLaw
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (linRead : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : linRead 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "I" => (Width k : Name F m ℓ s → Type)

variable (S : ProjectionPCPShortStrategy.Strategy (Width k : Name F m ℓ s → Type) ι κ)
    (D : Decoded S)

def clauseBad (r : Draw F m ℓ s) (a : (Point (I (left C r)) Bit → Bit)) : Prop :=
  match r with
  | .line _ _ _ => False
  | .inner j t w u =>
    clauseOK C (readBit linRead) sign j
      (decodeAnswer (aliceAnswer basis (questions C (.inner j t w u)).1 (read a))) = false
  | .outer j t w =>
    clauseOK C (readBit linRead) sign j
      (decodeAnswer (aliceAnswer basis (questions C (.outer j t w)).1 (read a))) = false

def clauseFailure (r : Draw F m ℓ s) : ℝ :=
  MixedBlock.prob S.state (D.P (left C r)) (D.Q (right C r))
    (fun a _ => clauseBad basis C linRead sign r a)

def slotSum (c : Constraint I) : ℝ :=
  ∑ j : Fin c.kind.arity, testerMatches S D ⟨c, j⟩

def usualClauseBudget (r : Draw F m ℓ s) : ℝ :=
  match clausePair basis C linRead hs hRead sign r with
  | none => 0
  | some (p, z) => slotSum S D p + slotSum S D z

theorem gates_imply_clause (j : Fin ℓ) (r₀ : Fin m → F) (t : F) (r : Fin s → F[X])
    (g : (Point (I (clauseName j r₀ t r)) Bit → Bit)) (hg : g ∈ traceCode) :
    let a := read g
    let P := decodeAnswer (aliceAnswer basis (.inr (.inr (j, r₀), t, r)) a)
    (g (witnessMask s k) = (g (literalMask basis C linRead hs hRead 0) + boolBit (sign j 0)) *
      (g (literalMask basis C linRead hs hRead 1) + boolBit (sign j 1))) →
    (g (witnessMask s k) * (g (literalMask basis C linRead hs hRead 2) + boolBit (sign j 2)) = 0) →
    clauseOK C (readBit linRead) sign (.inr (j, r₀)) P = true := by
  dsimp only
  intro hp hz
  have hm (i : Fin 3) : g (literalMask basis C linRead hs hRead i) =
      linRead ((decodeAnswer (aliceAnswer basis (.inr (.inr (j, r₀), t, r)) (read g))).eval
        (C.innerNodes i.succ)) :=
    (read_mask g hg (literalMask basis C linRead hs hRead i)).symm.trans
      (clauseMask_evaluates basis C linRead hs hRead j r₀ t r (read g) i)
  apply (clause_equations_match C linRead j r₀ sign _).2
  refine ⟨g (witnessMask s k), ?_, ?_⟩
  · rw [← hm 0, ← hm 1]
    exact hp
  · rw [← hm 2]
    exact hz

theorem concrete_clause_le {Y : Type} [Fintype Y] (j : Fin ℓ) (r₀ : Fin m → F)
    (t : F) (r : Fin s → F[X])
    (B : POVM Y κ) :
    let i := clauseName j r₀ t r
    let bad (a : (Point (I i) Bit → Bit)) :=
      clauseOK C (readBit linRead) sign (.inr (j, r₀))
        (decodeAnswer (aliceAnswer basis (.inr (.inr (j, r₀), t, r)) (read a))) = false
    MixedBlock.prob S.state (D.P i) B (fun a _ => bad a) ≤
      MixedBlock.prob S.state (D.P i) (D.Q i) (· ≠ ·) +
        slotSum S D (productConstraint basis C linRead hs hRead j r₀ t r (sign j)) +
        slotSum S D (zeroConstraint basis C linRead hs hRead j r₀ t r (sign j)) := by
  dsimp only
  let i := clauseName j r₀ t r
  let p := productConstraint basis C linRead hs hRead j r₀ t r (sign j)
  let z := zeroConstraint basis C linRead hs hRead j r₀ t r (sign j)
  let bp (a : (Point (I i) Bit → Bit)) : Fin p.kind.arity → Bit :=
    ![a (literalMask basis C linRead hs hRead 0),
      a (literalMask basis C linRead hs hRead 1), a (witnessMask s k)]
  let bz (a : (Point (I i) Bit → Bit)) : Fin z.kind.arity → Bit :=
    ![a (witnessMask s k), a (literalMask basis C linRead hs hRead 2)]
  let bad (a : (Point (I i) Bit → Bit)) :=
    clauseOK C (readBit linRead) sign (.inr (j, r₀))
      (decodeAnswer (aliceAnswer basis (.inr (.inr (j, r₀), t, r)) (read a))) = false
  have hBad (a : (Point (I i) Bit → Bit)) (ha : (D.Q i).effect a ≠ 0) (h : bad a) :
      ¬p.kind.legal (bp a) ∨ ¬z.kind.legal (bz a) := by
    by_contra! he
    have hg : a ∈ traceCode := by by_contra hbad; exact ha (D.Qsupp i a hbad)
    have hTrue := gates_imply_clause basis C linRead hs hRead sign j r₀ t r a hg he.1 he.2
    exact Bool.false_ne_true (h.symm.trans hTrue)
  have h := local_clause_transfer S.positive (D.P i) (D.Q i) B
    (S.alice (.tested p)) (S.alice (.tested z)) p.kind z.kind bp bz bad hBad
  have hp : (∑ j : Fin p.kind.arity,
      MixedBlock.prob S.state (S.alice (.tested p)) (D.Q i) (fun t a => p.kind.read t j ≠ bp a j)) =
      slotSum S D p := by
    apply sum_congr rfl
    intro j _
    fin_cases j <;> rfl
  have hz : (∑ j : Fin z.kind.arity,
      MixedBlock.prob S.state (S.alice (.tested z)) (D.Q i) (fun t a => z.kind.read t j ≠ bz a j)) =
      slotSum S D z := by
    apply sum_congr rfl
    intro j _
    fin_cases j <;> rfl
  rw [hp, hz] at h
  exact h

end Papers.LowTotalDegree.ProjectionPCPShortFieldClause
