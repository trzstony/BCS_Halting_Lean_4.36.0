module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeRepeated
import Mathlib.Tactic

/-! The folded wire key of each player is a function only of that player's
question tuple and representative. The three wire keys consequently allow
the same separated strategies, without giving a party the other's name. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeLocalKeys

open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORNative
open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeScore
open ProjectionPCPFoldNativeRepeated

def localKey {X I : Type} [Fintype I] {k : ℕ} (w : X → List Bool) (anchor : I)
    (q : (Fin k → X) × Rep anchor) : Question :=
  (List.ofFn (fun i => wordCode (w (q.1 i))), repCode anchor q.2)

theorem localKey_injective {X I : Type} [Fintype I] {k : ℕ} (w : X → List Bool)
    (anchor : I) (h : Function.Injective w) :
    Function.Injective (localKey (k := k) w anchor) := by
  intro a b he
  have hn := List.ofFn_injective (congrArg Prod.fst he)
  exact Prod.ext (funext fun i => h (wordCode_injective (congrFun hn i)))
    (repCode_injective anchor (congrArg Prod.snd he))

theorem foldedQuestions_local {X Y : Type} {k : ℕ} (wx : X → List Bool) (wy : Y → List Bool)
    (col : X → Y → Column) (n : X → Y → ℕ) (e : (Fin k → X) × (Fin k → Y)) (q : Reps k) :
    foldedQuestions (repeatedRows wx wy col n e) q =
      (localKey wx (0 : Alice k) (e.1,q.1), localKey wy (0 : Bob k) (e.2,q.2.1),
        localKey wx (0 : Alice k) (e.1,q.2.2)) := by
  simp only [foldedQuestions, repeatedRows, List.map_ofFn, concreteRow, localKey]
  rfl

end Papers.LowTotalDegree.ProjectionPCPFoldNativeLocalKeys
