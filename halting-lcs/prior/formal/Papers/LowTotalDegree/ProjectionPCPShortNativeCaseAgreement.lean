module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeConstraintExact
public import Papers.LowTotalDegree.ProjectionPCPShortNativeConstraintLoops
public import Papers.LowTotalDegree.ProjectionPCPFieldBitTicketDenominators
import Mathlib.Tactic

/-! The native occurrence expansion emits precisely one tested ticket
and the exact repair list at every slot of every original coin row. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeCaseAgreement

open Finset Papers.LowTotalDegree.Tuple BCSHalting.RecoveryPuncturedDesign
open ProjectionPCPFieldBitDraw ProjectionPCPShortVerifier ProjectionPCPShortTables
open ProjectionPCPFieldBitNativeCoordinateCodec ProjectionPCPFieldBitNativeMaskExact
open ProjectionPCPFieldBitNativeMaskWords ProjectionPCPShortOccurrence
open ProjectionPCPShortNativeBranch ProjectionPCPShortNativeRowCodec
open ProjectionPCPShortNativeSlots ProjectionPCPShortNativeVisibleCodec
open ProjectionPCPNativeTicketTable ProjectionPCPShortNativeBranchExact
open ProjectionPCPShortNativeConstraintLoops ProjectionPCPFieldBitCoinMass
open ProjectionPCPShortNativeConstraintExact
open ProjectionPCPFieldBitTicketDenominators ProjectionPCPFieldSampler

local notation "Bit" => ZMod 2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ s k : ℕ}

local notation "Names" => Name F m ℓ s
local notation "Widths" => (Width k : Names → Type)
local notation "Row" => Constraint Widths

theorem emitCase_perm (key : Names → Key) (r : Row) (n d : ℕ)
    (h : ∀ i, 2 ^ Fintype.card (Widths (r.position i).1) ≤
      nativeLayoutFieldBudget (maskBudget n)) :
    (expandCase ((n, rowWire (code key) (.tested r)), d)).Perm (semanticCase key r d) := by
  unfold expandCase semanticCase
  have ht : (rowWire (code key) (.tested r)).2.2.length = r.kind.arity := by
    change (List.ofFn (fun i : Fin r.kind.arity => code key (r.position i))).length = _
    rw [List.length_ofFn]
  have hC : caseOccurrenceDen ((n, rowWire (code key) (.tested r)), d) =
      d * r.kind.arity := by unfold caseOccurrenceDen; rw [ht]
  have hT : testedDenominator (rowWire (code key) (.tested r), d) =
      d * r.kind.arity * 3 := by unfold testedDenominator; rw [ht]
  rw [hC, emitTested, hT, emitRow_exact]
  apply (List.Perm.refl _).append
  change ((List.ofFn (fun i : Fin r.kind.arity => code key (r.position i))).flatMap _).Perm _
  have he : (List.ofFn (fun i : Fin r.kind.arity => i)).map
      (fun i => code key (r.position i)) = List.ofFn (fun i => code key (r.position i)) :=
    List.map_ofFn
  rw [← he, List.flatMap_map]
  apply List.Perm.flatMap_left
  intro i _
  exact emitRepair_perm key (r.position i).1 (r.position i).2 n (d * r.kind.arity) (h i)

variable [Algebra Bit F] {q : ℕ} (basis : F ≃ₗ[Bit] (Fin k → Bit))
  (C : Config F m ℓ q) (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1)
  (sign : Fin ℓ → Fin 3 → Bool)

set_option maxHeartbeats 900000 in
-- Match each of the four rows with its dependent occurrence type before expanding slots.
theorem emitConstraints_perm (key : Names → Key) (r : Draw F m ℓ s)
    (n : ℕ) (eq : EqInput) (opt : Option (RowWire × RowWire)) (d : ℕ)
    (hd : d = drawDenominator C r)
    (hWidth : eq.1.1.1.1.1 = Fintype.card (Widths (right C r)))
    (hBudget : ∀ i : Names, 2 ^ Fintype.card (Widths i) ≤ nativeLayoutFieldBudget (maskBudget n))
    (hEq : ∀ v : Point (Widths (right C r)) Bit,
      equalityRow (eq, maskWire (right C r) v.val) =
        rowWire (code key) (.tested (equalityConstraint basis C r v)))
    (hOpt : opt = (ProjectionPCPFieldBitLaw.clausePair basis C read hs hRead sign r).map
      (Prod.map (fun c => rowWire (code key) (.tested c))
        (fun c => rowWire (code key) (.tested c)))) :
    (emitConstraints ((n, eq, opt), d)).Perm
      ((Finset.univ : Finset (Point (Widths (right C r)) Bit)).toList.flatMap (fun v =>
        (List.ofFn (fun j : Fin 4 => j)).flatMap (fun j =>
          semanticCase key (coinRow basis C read hs hRead sign ⟨r, v, j⟩)
            (coinDenominator C ⟨r, v, j⟩)))) := by
  let p : LoopInput := ((n, eq, opt), d)
  have hMasks : rightMasks p = maskWords (n, Fintype.card (Widths (right C r))) := by
    change maskWords (n, eq.1.1.1.1.1) = _
    rw [hWidth]
  have hDen (v : Point (Widths (right C r)) Bit) (j : Fin 4) :
      parityCoinDen p = coinDenominator C ⟨r, v, j⟩ := by
    unfold parityCoinDen coinDenominator
    rw [hMasks, maskWords_length n (right C r) (hBudget _)]
    exact congrArg (fun d => d * Fintype.card (Point (Widths (right C r)) Bit) * 4) hd
  change ((rightMasks p).flatMap (fun v => expandMask (p, v))).Perm _
  rw [hMasks]
  refine ((maskWords_perm n (right C r) (hBudget _)).flatMap_right _).trans ?_
  rw [List.flatMap_map]
  apply List.Perm.flatMap_left
  intro v _
  let encode : Row → RowWire := fun c => rowWire (code key) (.tested c)
  have he : clauseChoices (p, maskWire (right C r) v.val) =
      (List.ofFn (fun j : Fin 4 => j)).map
        (fun j => encode (coinRow basis C read hs hRead sign ⟨r, v, j⟩)) := by
    change rowChoices (equalityRow (eq, maskWire (right C r) v.val), opt) = _
    rw [hEq, hOpt]
    change rowChoices (encode (equalityConstraint basis C r v), _) = _
    rw [rowChoices_map, rowChoices_ofFn]
    simp only [List.map_ofFn, Function.comp_def, coinRow]
    cases ProjectionPCPFieldBitLaw.clausePair basis C read hs hRead sign r with
    | none => rfl
    | some p => cases p; rfl
  unfold expandMask
  rw [he, List.flatMap_map]
  apply List.Perm.flatMap_left
  intro j _
  rw [hDen v j]
  exact emitCase_perm key (coinRow basis C read hs hRead sign ⟨r, v, j⟩) n _ (fun i => hBudget _)

end Papers.LowTotalDegree.ProjectionPCPShortNativeCaseAgreement
