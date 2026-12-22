import AbstractEJGraph
import Papers.LowTotalDegree.BCSHalting.EJGraphTriangle
import Mathlib.Tactic

/-! Fixed fields over the abstract six-vertex graph. Any graph
edge difference in the closed sum of the constant and
vertex-fixed fields is fixed by the corresponding edge group. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.AbstractEJFixedFields

open Papers.LowTotalDegree.BCSHalting

open AbstractEJRootBlocks AbstractEJGraph EJGraphSix EJGraphCompression
open HilbertSubgroupProjection
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def const (x : H) : Fields H := WithLp.toLp 2 (fun _ => x)

def constantFields : Submodule ℝ (Fields H) where
  carrier := {f | ∀ i : Vert, f i = f 0}
  zero_mem' := fun _ => rfl
  add_mem' {f g} hf hg i := by
    change f i + g i = f 0 + g 0
    rw [hf i, hg i]
  smul_mem' c f hf i := by
    change c • f i = c • f 0
    rw [hf i]

omit [CompleteSpace H] in
theorem const_mem (x : H) : const x ∈ constantFields := fun _ => rfl

omit [CompleteSpace H] in
theorem constantFields_isClosed :
    IsClosed ((constantFields : Submodule ℝ (Fields H)) : Set (Fields H)) := by
  have he : ((constantFields : Submodule ℝ (Fields H)) : Set (Fields H)) =
      ⋂ i : Vert, {f : Fields H | f i = f 0} := by
    ext f
    rw [Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq (PiLp.continuous_apply _ _ i)
    (PiLp.continuous_apply _ _ 0)

instance : CompleteSpace (constantFields : Submodule ℝ (Fields H)) :=
  constantFields_isClosed.completeSpace_coe

omit [CompleteSpace H] in
theorem in_constant_orthogonal_iff_mean_zero (g : Fields H) :
    g ∈ (constantFields : Submodule ℝ (Fields H))ᗮ ↔ ∑ i, g i = 0 := by
  constructor
  · intro h
    have he := (Submodule.mem_orthogonal _ _).1 h _ (const_mem (∑ i, g i))
    rw [PiLp.inner_apply] at he
    change ∑ i, ⟪∑ j, g j, g i⟫_ℝ = 0 at he
    rw [← inner_sum] at he
    exact inner_self_eq_zero.mp he
  · intro h
    apply (Submodule.mem_orthogonal _ _).2
    intro b hb
    rw [PiLp.inner_apply]
    have hb' : ∀ i : Vert, b i = b 0 := hb
    simp_rw [hb', ← inner_sum, h, inner_zero_right]

variable {I A G : Type} [Group G] [Ring A] [RootSystem I A G]
variable (color : I → Fin 3) (U : G →* H ≃ₗᵢ[ℝ] H)

def vertexFields : Submodule ℝ (Fields H) where
  carrier := {f | ∀ i : Vert, f i ∈ fixed U (vertex (A := A) color i)}
  zero_mem' := fun _ => zero_mem _
  add_mem' {_f _g} hf hg i := add_mem (hf i) (hg i)
  smul_mem' c _f hf i := (fixed U (vertex (A := A) color i)).smul_mem c (hf i)

omit [CompleteSpace H] in
theorem vertexFields_isClosed : IsClosed (vertexFields (A := A) color U : Set (Fields H)) := by
  have he : (vertexFields (A := A) color U : Set (Fields H)) =
      ⋂ i : Vert, {f : Fields H | f i ∈ fixed U (vertex (A := A) color i)} := by
    ext f
    rw [Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun i =>
    (fixed_isClosed U (vertex (A := A) color i)).preimage (PiLp.continuous_apply _ _ i)

instance : CompleteSpace (vertexFields (A := A) color U) := (vertexFields_isClosed (A := A) color U).completeSpace_coe

def closedFields : Submodule ℝ (Fields H) :=
  (constantFields ⊔ vertexFields (A := A) color U).topologicalClosure

def zeroMeanFields : Submodule ℝ (Fields H) := closedFields (A := A) color U ⊓ constantFieldsᗮ

omit [CompleteSpace H] in
theorem zeroMeanFields_isClosed : IsClosed (zeroMeanFields (A := A) color U : Set (Fields H)) := by
  change IsClosed ((closedFields (A := A) color U : Set (Fields H)) ∩
    ((constantFields : Submodule ℝ (Fields H))ᗮ : Set (Fields H)))
  apply IsClosed.inter _ (Submodule.isClosed_orthogonal _)
  unfold closedFields
  rw [Submodule.topologicalClosure_coe]
  exact isClosed_closure

instance : CompleteSpace (zeroMeanFields (A := A) color U) :=
  (zeroMeanFields_isClosed (A := A) color U).completeSpace_coe

def diff (f : Fields H) (i j : Vert) : H := f i - f j

omit [CompleteSpace H] in
theorem fixed_diff (f : Fields H) (hf : f ∈ closedFields (A := A) color U)
    (i j : Vert) (P : Subgroup G) (hP : P ≤ vertex (A := A) color i ⊓ vertex (A := A) color j) :
    diff f i j ∈ fixed U P := by
  let D : Fields H →L[ℝ] H := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Vert => H) i -
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Vert => H) j
  let E := (fixed U P).comap D.toLinearMap
  have hE : IsClosed (E : Set (Fields H)) :=
    (fixed_isClosed U P).preimage D.continuous
  have hC : constantFields ⊔ vertexFields (A := A) color U ≤ E := by
    apply sup_le
    · intro b hb
      change b i - b j ∈ fixed U P
      have he : ∀ v : Vert, b v = b 0 := hb
      rw [he i, he j, sub_self]
      exact zero_mem _
    · intro b hb
      change b i - b j ∈ fixed U P
      exact sub_mem (fixed_anti U (hP.trans inf_le_left) (hb i))
        (fixed_anti U (hP.trans inf_le_right) (hb j))
  exact (Submodule.topologicalClosure_minimal _ hC hE) hf

omit [CompleteSpace H] in
theorem shortA_fixed (hSurj : Function.Surjective color)
    (f : Fields H) (hf : f ∈ closedFields (A := A) color U) (i : Vert) :
    diff f i (shortA i) ∈ fixed U (shortGroupA (A := A) color i) :=
  fixed_diff (A := A) color U f hf _ _ _ (shortA_endpoints (A := A) color hSurj i)

omit [CompleteSpace H] in
theorem shortB_fixed (hSurj : Function.Surjective color)
    (f : Fields H) (hf : f ∈ closedFields (A := A) color U) (i : Vert) :
    diff f i (shortB i) ∈ fixed U (shortGroupB (A := A) color i) :=
  fixed_diff (A := A) color U f hf _ _ _ (shortB_endpoints (A := A) color hSurj i)

omit [CompleteSpace H] in
theorem longA_fixed (f : Fields H) (hf : f ∈ closedFields (A := A) color U) (i : Vert) :
    diff f i (longA i) ∈ fixed U (left (A := A) color i) :=
  fixed_diff (A := A) color U f hf _ _ _ (longA_endpoints (A := A) color i)

omit [CompleteSpace H] in
theorem longB_fixed (f : Fields H) (hf : f ∈ closedFields (A := A) color U) (i : Vert) :
    diff f i (longB i) ∈ fixed U (right (A := A) color i) :=
  fixed_diff (A := A) color U f hf _ _ _ (longB_endpoints (A := A) color i)

theorem vertex_sup_eq_top (hSurj : Function.Surjective color) :
    (⨆ i : Vert, vertex (G := G) (A := A) color i) = ⊤ := by
  rw [← blocks_generate (G := G) (A := A) color hSurj]
  apply le_antisymm
  · apply iSup_le
    intro i
    apply sup_le
    · exact le_iSup_of_le (rowColor i) (le_iSup_of_le (midColor i)
        (le_iSup (fun _ : rowColor i ≠ midColor i => left (G := G) (A := A) color i) (row_ne_mid i)))
    · exact le_iSup_of_le (midColor i) (le_iSup_of_le (colColor i)
        (le_iSup (fun _ : midColor i ≠ colColor i => right (G := G) (A := A) color i) (mid_ne_col i)))
  · apply iSup_le
    intro b
    apply iSup_le
    intro c
    apply iSup_le
    intro hbc
    have he : ∃ i : Vert, rowColor i = b ∧ colColor i = c := by
      fin_cases b <;> fin_cases c
      all_goals
        first | exact (hbc rfl).elim | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ |
          exact ⟨2, rfl, rfl⟩ | exact ⟨3, rfl, rfl⟩ | exact ⟨4, rfl, rfl⟩ |
          exact ⟨5, rfl, rfl⟩
    obtain ⟨i, hi, hj⟩ := he
    rw [← hi, ← hj]
    exact (center_le_vertex (A := A) color hSurj i).trans (le_iSup (vertex (A := A) color) i)

omit [CompleteSpace H] in
theorem constant_mem_vertexFields_iff (hSurj : Function.Surjective color) (v : H) :
    const v ∈ vertexFields (A := A) color U ↔ v ∈ fixed U ⊤ := by
  constructor
  · intro h
    rw [fixed_le_stabilizer, ← vertex_sup_eq_top (G := G) (A := A) color hSurj, iSup_le_iff]
    intro i
    exact (fixed_le_stabilizer U _ v).1 (h i)
  · intro h i
    exact fixed_anti U le_top h

end HaltingLCS.SpectralRoots.AbstractEJFixedFields
