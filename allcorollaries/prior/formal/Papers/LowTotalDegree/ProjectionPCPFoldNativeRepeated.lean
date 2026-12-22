module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeEnumeration
import Mathlib.Tactic

/-! The repetition support, numerators, and coordinatewise projection are
constructed from the base typed wire. No separate repeated-support
readback or post-repetition arithmetic assumption is required. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeRepeated

open Finset QuantumParallelRepetition
open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORKernel
open BCSHalting.ThreePlayerXORNative
open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeScore
open ProjectionPCPFoldNativeRational ProjectionPCPFoldNativeEnumeration
open ProjectionPCPCompactXOR

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

abbrev PositiveEdge (n : X → Y → ℕ) := {e : X × Y // 0 < n e.1 e.2}

def concreteRow (wx : X → List Bool) (wy : Y → List Bool) (col : X → Y → Column)
    (n : X → Y → ℕ) (e : X × Y) : Row :=
  (wx e.1, wy e.2, col e.1 e.2, n e.1 e.2)

def repeatedEdge (n : X → Y → ℕ) (k : ℕ) : (Fin k → PositiveEdge n) ↪
    ((Fin k → X) × (Fin k → Y)) where
  toFun a := (fun i => (a i).val.1, fun i => (a i).val.2)
  inj' := by
    intro a b h
    funext i
    apply Subtype.ext
    exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)

def repeatedSupport (n : X → Y → ℕ) (k : ℕ) : Finset ((Fin k → X) × (Fin k → Y)) :=
  univ.map (repeatedEdge n k)

def repeatedRows (wx : X → List Bool) (wy : Y → List Bool) (col : X → Y → Column)
    (n : X → Y → ℕ) {k : ℕ} (e : (Fin k → X) × (Fin k → Y)) : List Row :=
  List.ofFn (fun i => concreteRow wx wy col n (e.1 i, e.2 i))

def repeatedRational (n : X → Y → ℕ) (D k : ℕ) (x : Fin k → X) (y : Fin k → Y) : ℚ :=
  ((∏ i, n (x i) (y i) : ℕ) : ℚ) / (D : ℚ) ^ k

def repeatedProject (col : X → Y → Column) {k : ℕ} (x : Fin k → X) (y : Fin k → Y) :
    Alice k → Bob k :=
  fun a i => if col (x i) (y i) (a i) then 1 else 0

omit [DecidableEq X] [DecidableEq Y] in
theorem repeated_wireSupport (wx : X → List Bool) (wy : Y → List Bool) (col : X → Y → Column)
    (n : X → Y → ℕ) (D k : ℕ) (p : List Row) (e : Fin p.length ≃ PositiveEdge n)
    (hrow : ∀ i, p[i] = concreteRow wx wy col n (e i).val) :
    WireSupport k D p (repeatedSupport n k) (repeatedRows wx wy col n)
      (repeatedRational n D k) (repeatedProject col) := by
  classical
  constructor
  · intro f
    rw [sum_tuples_equiv p k (fun e : PositiveEdge n => concreteRow wx wy col n e.val) e hrow,
      repeatedSupport, Finset.sum_map]
    rfl
  · intro e he
    have hn : ¬ ∀ i : Fin k, 0 < n (e.1 i) (e.2 i) := by
      intro hp
      let a (i : Fin k) : PositiveEdge n := ⟨(e.1 i,e.2 i), hp i⟩
      exact he (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hzero : (∏ j : Fin k, n (e.1 j) (e.2 j)) = 0 :=
      prod_eq_zero (mem_univ i) (Nat.eq_zero_of_le_zero hi)
    simp [repeatedRational, hzero]
  · intro e _
    simp [tupleNumerator, repeatedRows, concreteRow, List.map_ofFn, List.prod_ofFn,
      Int.cast_prod, Nat.cast_prod, repeatedRational]
  · intro e _
    funext a i
    have hi : i.val < (repeatedRows wx wy col n e).length := by simp [repeatedRows]
    have hg : (repeatedRows wx wy col n e)[i.val]? =
        some (concreteRow wx wy col n (e.1 i, e.2 i)) := by
      rw [List.getElem?_eq_getElem hi]
      simp only [repeatedRows, List.getElem_ofFn]
    simp only [columnProjection, repeatedProject, rowColumns, hg, Option.map_some,
      Option.getD_some, concreteRow]

/-- The actual normalized Bell coefficients of the repeated game, as an exact
evaluation of the native signed rational wire on every rational correlator.
Only the base typed support enumeration and literal base row readback are
needed. -/
theorem nativeScore_eq_repeatedBell (G : Game X Y (Fin 4) (ZMod 2))
    (wx : X → List Bool) (wy : Y → List Bool) (col : X → Y → Column)
    (n : X → Y → ℕ) (D k : ℕ) {r : ℚ} (K : FixedKernel k r)
    (hD : 0 < D) (p : List Row) (e : Fin p.length ≃ PositiveEdge n)
    (hrow : ∀ i, p[i] = concreteRow wx wy col n (e i).val)
    (hw : ∀ x y, G.questionWeight x y = (n x y : ℝ) / D)
    (π : X → Y → Fin 4 → ZMod 2) (hπ : ∀ x y a, π x y a = if col x y a then 1 else 0)
    (c : Questions → ℚ) :
    (nativeScore (compile K p) c : ℝ) =
      ∑ q : Displayed ((Fin k → X) × (Fin k → Y)) (0 : Alice k) (0 : Bob k),
        coefficient (G.repeat k) (fun x y a i => π (x i) (y i) (a i)) 0 0 (r : ℝ) q *
          (c (foldedQuestions (repeatedRows wx wy col n q.1) q.2) : ℝ) := by
  have he : repeatedProject (k := k) col = (fun x y a i => π (x i) (y i) (a i)) := by
    funext x y a i
    exact (hπ _ _ _).symm
  rw [← he]
  refine nativeScore_cast_eq_bell K hD p (repeatedSupport n k) (repeatedRows wx wy col n)
    (repeatedRational n D k) (repeatedProject col)
    (repeated_wireSupport wx wy col n D k p e hrow) c (G.repeat k) ?_
  intro x y
  rw [repeatedRational, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast]
  exact repeated_weight_products G n D hw k x y

end Papers.LowTotalDegree.ProjectionPCPFoldNativeRepeated
