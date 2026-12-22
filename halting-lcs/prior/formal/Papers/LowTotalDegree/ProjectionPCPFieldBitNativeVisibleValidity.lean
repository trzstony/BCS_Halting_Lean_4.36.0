module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCoordinateCodec
public import Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitGame
public import Papers.LowTotalDegree.ProjectionPCPFieldBitMarginals
import Mathlib.Tactic

/-! Every actual visible Alice position and Bob coordinate lies in the
sampled subset on which the compact noise-based field names are injective. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeVisibleValidity

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitNativeNameCodec ProjectionPCPFieldBitNativeCoordinateCodec
open ProjectionPCPFieldBitCoinMass ProjectionPCPFieldBitLaw ProjectionPCPFieldBitGameCoins
open ProjectionPCPFieldBitMarginals ProjectionPCPFieldBitExplicitGame
open ProjectionPCPShortTables ProjectionPCPShortVerifier BCSHalting.RecoveryPuncturedDesign

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Widths" => (Width k : Name F m ℓ s → Type)

omit [Algebra Bit F] in
theorem endpoint_valid (r : Draw F m ℓ s) (i : Fin 2) : validName C (endpoint C r i) := by
  unfold endpoint
  split
  · exact left_valid C r
  · exact right_valid C r

theorem equalityPosition_valid (r : Draw F m ℓ s) (v : Point (Width k (right C r)) Bit)
    (i : Fin (equalityConstraint basis C r v).kind.arity) :
    validCoordinate C ((equalityConstraint basis C r v).position i) := by
  change validName C ((equalityConstraint basis C r v).position i).1
  rcases parity_position_name basis C r v i with he | he
  · rw [he]
    exact left_valid C r
  · rw [he]
    exact right_valid C r

theorem coinRow_valid (e : Coin C s k) :
    ∀ i, validCoordinate C ((coinRow basis C read hs hRead sign e).position i) := by
  obtain ⟨r, v, j⟩ := e
  cases hp : clausePair basis C read hs hRead sign r with
  | none =>
    have he : coinRow basis C read hs hRead sign ⟨r, v, j⟩ = equalityConstraint basis C r v := by
      unfold coinRow
      dsimp only
      rw [hp]
    rw [he]
    exact equalityPosition_valid basis C r v
  | some p =>
    obtain ⟨p, z⟩ := p
    obtain ⟨hp', hz'⟩ := clausePair_position_name basis C read hs hRead sign r p z hp
    have hP : ∀ i, validCoordinate C (p.position i) := by
      intro i
      change validName C (p.position i).1
      rw [hp' i]
      exact left_valid C r
    have hZ : ∀ i, validCoordinate C (z.position i) := by
      intro i
      change validName C (z.position i).1
      rw [hz' i]
      exact left_valid C r
    have he : coinRow basis C read hs hRead sign ⟨r, v, j⟩ =
        ![equalityConstraint basis C r v, equalityConstraint basis C r v, p, z] j := by
      unfold coinRow
      dsimp only
      rw [hp]
    rw [he]
    fin_cases j
    · exact equalityPosition_valid basis C r v
    · exact equalityPosition_valid basis C r v
    · exact hP
    · exact hZ

theorem observed_valid (a : OccurrenceCoin basis C read hs hRead sign) :
    validCoordinate C (observedOccurrence basis C read hs hRead sign a) :=
  coinRow_valid basis C read hs hRead sign a.1 a.2

theorem shortAlice_valid (a : ShortCoin basis C read hs hRead sign) :
    ∀ j : Fin (shortQuestions basis C read hs hRead sign a).1.arity,
      validCoordinate C ((shortQuestions basis C read hs hRead sign a).1.position j) := by
  rcases a with a | a | a
  · intro i
    exact endpoint_valid C a.1 a.2.1
  · intro i
    exact observed_valid basis C read hs hRead sign a.1
  · exact coinRow_valid basis C read hs hRead sign a.1

theorem shortBob_valid (a : ShortCoin basis C read hs hRead sign) :
    validCoordinate C (shortQuestions basis C read hs hRead sign a).2 := by
  rcases a with a | a | a
  · exact endpoint_valid C a.1 a.2.1
  · exact observed_valid basis C read hs hRead sign a.1
  · exact observed_valid basis C read hs hRead sign a

theorem actualAlice_valid (a : AliceName basis C read hs hRead sign) :
    ∀ j : Fin a.val.arity, validCoordinate C (a.val.position j) := by
  classical
  obtain ⟨c, _, h⟩ := Finset.mem_image.mp a.property
  rw [← h]
  exact shortAlice_valid basis C read hs hRead sign c.val

theorem actualBob_valid (b : BobName basis C read hs hRead sign) :
    validCoordinate C b.val := by
  classical
  obtain ⟨c, _, h⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp b.property
  rw [← h]
  exact shortBob_valid basis C read hs hRead sign c.val

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeVisibleValidity
