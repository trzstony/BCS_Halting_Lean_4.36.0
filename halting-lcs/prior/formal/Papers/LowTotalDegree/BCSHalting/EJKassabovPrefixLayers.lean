module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

/-! The first-live-coordinate orthogonal decomposition in the
row and column rank lifts of Kassabov's relative estimate.
It works with arbitrary closed slot-fixed subspaces, including
fixation under the entire infinite additive coefficient group. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovPrefixLayers

open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {n : ℕ} (F : Fin n → Submodule ℝ H)

def slotPrefix (k : ℕ) : Submodule ℝ H := ⨅ i : Fin n, if i.val < k then F i else ⊤

omit [CompleteSpace H] in
theorem prefix_anti : Antitone (slotPrefix F) := by
  intro a b hab
  apply le_iInf
  intro i
  by_cases hi : i.val < a
  · have hi' := lt_of_lt_of_le hi hab
    simpa [slotPrefix, hi, hi'] using (iInf_le (fun j : Fin n => if j.val < b then F j else ⊤) i)
  · simp [hi]

omit [CompleteSpace H] in
theorem prefix_mem (k : ℕ) (v : H) :
    v ∈ slotPrefix F k ↔ ∀ i : Fin n, i.val < k → v ∈ F i := by
  unfold slotPrefix
  rw [Submodule.mem_iInf]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    by_cases hi : i.val < k
    · simpa [hi] using h i hi
    · simp [hi]

omit [CompleteSpace H] in
theorem prefix_zero : slotPrefix F 0 = ⊤ := by simp [slotPrefix]

omit [CompleteSpace H] in
theorem prefix_fin : slotPrefix F n = ⨅ i : Fin n, F i := by
  simp [slotPrefix]

variable [∀ i, (F i).HasOrthogonalProjection]

omit [CompleteSpace H] in
theorem prefix_isClosed (k : ℕ) : IsClosed (slotPrefix F k : Set H) := by
  have he : (slotPrefix F k : Set H) = ⋂ i : Fin n, {v : H | i.val < k → v ∈ F i} := by
    ext v
    rw [Set.mem_iInter]
    exact prefix_mem F k v
  rw [he]
  apply isClosed_iInter
  intro i
  by_cases hi : i.val < k
  · have hc : IsClosed (F i : Set H) := by
      rw [← (F i).orthogonal_orthogonal]
      exact (F i)ᗮ.isClosed_orthogonal
    simpa [hi] using hc
  · simp [hi]


instance (k : ℕ) : CompleteSpace (slotPrefix F k) := (prefix_isClosed F k).completeSpace_coe

def layer (k : ℕ) : Submodule ℝ H := slotPrefix F k ⊓ (slotPrefix F (k + 1))ᗮ

omit [CompleteSpace H] in
theorem layer_isClosed (k : ℕ) : IsClosed (layer F k : Set H) :=
  (prefix_isClosed F k).inter (slotPrefix F (k + 1)).isClosed_orthogonal

instance (k : ℕ) : CompleteSpace (layer F k) := (layer_isClosed F k).completeSpace_coe

omit [CompleteSpace H] [∀ i, (F i).HasOrthogonalProjection] in
theorem layer_orthogonal {j k : ℕ} (hjk : j < k) : layer F k ≤ (layer F j)ᗮ := by
  intro x hx
  have hX : x ∈ slotPrefix F (j + 1) :=
    prefix_anti F (Nat.succ_le_of_lt hjk) hx.1
  intro y hy
  rw [real_inner_comm]
  exact hy.2 x hX

theorem layer_projection (k : ℕ) (v : H) :
    (layer F k).starProjection v =
      (slotPrefix F k).starProjection v - (slotPrefix F (k + 1)).starProjection v := by
  let Z := slotPrefix F k
  let W := slotPrefix F (k + 1)
  let z := Z.starProjection v
  let w := W.starProjection v
  have hWZ : W ≤ Z := prefix_anti F (Nat.le_succ k)
  have hz : z ∈ Z := Z.starProjection_apply_mem v
  have hw : w ∈ W := W.starProjection_apply_mem v
  have he : W.starProjection z = w :=
    congrArg (fun T : H →L[ℝ] H => T v) (Submodule.starProjection_comp_starProjection_of_le hWZ)
  have hs : z - w ∈ Wᗮ := by
    rw [← he]
    exact W.sub_starProjection_mem_orthogonal z
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨sub_mem hz (hWZ hw), hs⟩
  · have hx : v - z ∈ (layer F k)ᗮ :=
      Submodule.orthogonal_le (inf_le_left : layer F k ≤ Z) (Z.sub_starProjection_mem_orthogonal v)
    have hy : w ∈ (layer F k)ᗮ :=
      Submodule.orthogonal_le (inf_le_right : layer F k ≤ Wᗮ) (W.le_orthogonal_orthogonal hw)
    have hf : v - (z - w) = v - z + w := by abel
    rw [hf]
    exact add_mem hx hy

theorem layer_energy (k : ℕ) (v : H) :
    ‖(slotPrefix F k).starProjection v‖ ^ 2 =
      ‖(slotPrefix F (k + 1)).starProjection v‖ ^ 2 + ‖(layer F k).starProjection v‖ ^ 2 := by
  let W := slotPrefix F (k + 1)
  let z := (slotPrefix F k).starProjection v
  have he : W.starProjection z = W.starProjection v :=
    congrArg (fun T : H →L[ℝ] H => T v)
      (Submodule.starProjection_comp_starProjection_of_le (prefix_anti F (Nat.le_succ k)))
  have h := W.norm_sq_eq_add_norm_sq_starProjection z
  rw [Submodule.starProjection_orthogonal_val, he] at h
  rw [layer_projection]
  exact h

theorem layer_energy_telescopes (r m : ℕ) (v : H) :
    ∑ i ∈ Finset.range m, ‖(layer F (r + i)).starProjection v‖ ^ 2 =
      ‖(slotPrefix F r).starProjection v‖ ^ 2 - ‖(slotPrefix F (r + m)).starProjection v‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_succ]
    linarith only [layer_energy F (r + m) v]

end Papers.LowTotalDegree.BCSHalting.EJKassabovPrefixLayers
