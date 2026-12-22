module

public import Papers.LowTotalDegree.BCSHalting.AffineGameReuse
public import Papers.LowTotalDegree.BCSHalting.BinaryAffineExtraction
public import Papers.LowTotalDegree.BCSHalting.OutcomeLegalize

/-! The Fourier-decoded answers lie in the extension field. The directed
outcome map pushes them into the binary affine game without weakening the
win probability. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AffineGameReuse

open QuantumParallelRepetition

variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq V]
  [AddCommGroup V] [Module (ZMod 2) V]

/-- Extension of the same affine predicate, with offset multiplied by r. -/
def extendedGame {k b : ℕ} (D : Data X Y k) (h : ∀ x, D.width x ≤ b) (r : V) :
    Game X Y (Fin b → V) (Fin k → V) where
  questionWeight x y := D.weight x y
  weight_nonneg x y := (asGame D h).weight_nonneg x y
  weight_normalized := (asGame D h).weight_normalized
  predicate x y a out := decide (∀ i,
    out i = (∑ j, D.linear x y i j • a (Fin.castLE (h x) j)) + D.offset x y i • r)

theorem extendedGame_value_le {k b : ℕ} (D : Data X Y k)
    (h : ∀ x, D.width x ≤ b) {r : V} (hr : r ≠ 0) :
    entangledValue (extendedGame D h r) ≤ entangledValue (asGame D h) := by
  obtain ⟨φ, hφ, _⟩ := BinaryAffineExtraction.exists_extract (J := Fin k)
    (I := Fin b) r hr
  refine OutcomeLegalize.value_le (G := extendedGame D h r) (H := asGame D h)
    (fun _ a i => φ (a i)) (fun _ a i => φ (a i)) rfl ?_
  intro x y a out _ ha
  apply (asGame_predicate D h x y _ _).mpr
  intro i
  have he : ∀ j, out j = (∑ t, D.linear x y j t • a (Fin.castLE (h x) t)) +
      D.offset x y j • r := of_decide_eq_true ha
  rw [he i]
  simp only [map_add, map_sum, LinearMap.map_smul, restrictBits, Data.signedAnswer,
    smul_eq_mul, hφ, mul_one]

section MatrixGraph

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- Extend the source matrix by zero columns, exactly matching the ignored
coordinates in the padded answers. -/
def paddedLinear {k b : ℕ} (D : Data X Y k) (x : X) (y : Y) :
    Matrix (Fin k) (Fin b) F :=
  fun i j => if hj : j.val < D.width x then
    algebraMap (ZMod 2) F (D.linear x y i ⟨j.val, hj⟩) else 0

omit [Fintype F] in
theorem paddedLinear_mulVec {k b : ℕ} (D : Data X Y k) (h : ∀ x, D.width x ≤ b)
    (x : X) (y : Y) (a : Fin b → F) (i : Fin k) :
    (paddedLinear D x y).mulVec a i =
      ∑ j, D.linear x y i j • a (Fin.castLE (h x) j) := by
  unfold Matrix.mulVec dotProduct
  let e : Fin (D.width x) ↪ Fin b := ⟨Fin.castLE (h x), Fin.castLE_injective _⟩
  let f (j : Fin b) := paddedLinear D x y i j * a j
  change ∑ j, f j = _
  calc
    _ = ∑ j ∈ Finset.univ.map e, f j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      have hlt : ¬ j.val < D.width x := fun hh =>
        hj (Finset.mem_map.mpr ⟨⟨j.val, hh⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [f, paddedLinear, hlt]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      change paddedLinear D x y i (Fin.castLE (h x) j) * _ = _
      simp [e, paddedLinear, j.isLt, Algebra.smul_def]

variable [DecidableEq F]

theorem extendedGame_predicate_graph {k b : ℕ} (D : Data X Y k) (h : ∀ x, D.width x ≤ b)
    (r : F) (x : X) (y : Y) (a : Fin b → F) (out : Fin k → F) :
    (extendedGame D h r).predicate x y a out = true ↔
      out = (paddedLinear D x y).mulVec a +
        r • (fun i => algebraMap (ZMod 2) F (D.offset x y i)) := by
  change decide (∀ i, out i = _) = true ↔ _
  rw [decide_eq_true_eq, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Pi.add_apply, Pi.smul_apply, paddedLinear_mulVec D h, Algebra.smul_def, smul_eq_mul, mul_comm]

end MatrixGraph

end Papers.LowTotalDegree.BCSHalting.AffineGameReuse
