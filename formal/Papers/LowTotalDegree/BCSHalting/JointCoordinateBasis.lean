module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Order.ModularLattice
import Mathlib.Tactic

/-! A common adapted basis for two arbitrary subspaces, with separate
coordinates for their intersection and for both residual spans. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.JointCoordinateBasis

universe u
variable {F : Type*} {E : Type u} [Field F] [AddCommGroup E] [Module F E]

/-- A common complement to the intersection gives the two inside
complements, with the second one disjoint from the whole first span. -/
theorem exists_complements (U W : Submodule F E) :
    ∃ U₀ W₀ : Submodule F E, U₀ ≤ U ∧ W₀ ≤ W ∧
      U ⊓ W ⊔ U₀ = U ∧ U ⊓ W ⊔ W₀ = W ∧
      Disjoint (U ⊓ W) U₀ ∧ Disjoint U W₀ := by
  let D := U ⊓ W
  obtain ⟨C, hC⟩ := D.exists_isCompl
  have hUt : D ⊔ (U ⊓ C) = U := by
    rw [inf_comm U C, ← sup_inf_assoc_of_le C (show D ≤ U from inf_le_left),
      hC.sup_eq_top, top_inf_eq]
  have hWt : D ⊔ (W ⊓ C) = W := by
    rw [inf_comm W C, ← sup_inf_assoc_of_le C (show D ≤ W from inf_le_right),
      hC.sup_eq_top, top_inf_eq]
  refine ⟨U ⊓ C, W ⊓ C, inf_le_left, inf_le_left, hUt, hWt,
    hC.disjoint.mono_right inf_le_right, ?_⟩
  rw [disjoint_iff, ← inf_assoc]
  exact hC.disjoint.eq_bot

theorem basis_submodule_span {ι : Type*} (P : Submodule F E) (b : Module.Basis ι F P) :
    Submodule.span F (Set.range fun i => (b i).val) = P := by
  change Submodule.span F (Set.range (P.subtype ∘ b)) = P
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem span_sumElim {ι κ : Type*} (v : ι → E) (w : κ → E) :
    Submodule.span F (Set.range (Sum.elim v w)) =
      Submodule.span F (Set.range v) ⊔ Submodule.span F (Set.range w) := by
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩

theorem sumExtend_apply_inl {ι : Type*} {v : ι → E}
    (h : LinearIndependent F v) (i : ι) :
    Module.Basis.sumExtend h (Sum.inl i) = v i := by
  classical
  simp [Module.Basis.sumExtend]
  rfl

/-- One global basis whose ordered index groups distinguish common
coordinates, the first and second residual spans, and the unused axes. -/
structure JointBasis (U W : Submodule F E) where
  common : ℕ
  left : ℕ
  right : ℕ
  extra : Type u
  basis : Module.Basis (((Fin common ⊕ Fin left) ⊕ Fin right) ⊕ extra) F E
  common_dim : common = Module.finrank F ↥(U ⊓ W)
  left_dim : left ≤ Module.finrank F U
  right_dim : right ≤ Module.finrank F W
  common_span : Submodule.span F
    (Set.range fun i : Fin common => basis (Sum.inl (Sum.inl (Sum.inl i)))) = U ⊓ W
  left_span : Submodule.span F
    (Set.range fun i : Fin common ⊕ Fin left => basis (Sum.inl (Sum.inl i))) = U
  right_span : Submodule.span F
    (Set.range (Sum.elim (fun i : Fin common => basis (Sum.inl (Sum.inl (Sum.inl i))))
       (fun j : Fin right => basis (Sum.inl (Sum.inr j))))) = W

/-- Every pair of subspaces has an actual common adapted basis,
with exact intersection dimension and controlled residual dimensions. -/
def jointBasis [FiniteDimensional F E] (U W : Submodule F E) : JointBasis U W := by
  classical
  let D := U ⊓ W
  let data := exists_complements U W
  let U₀ := data.choose
  let W₀ := data.choose_spec.choose
  have hp := data.choose_spec.choose_spec
  let bD := Module.finBasis F D
  let bU := Module.finBasis F U₀
  let bW := Module.finBasis F W₀
  let vD (i : Fin (Module.finrank F D)) : E := (bD i).val
  let vU (i : Fin (Module.finrank F U₀)) : E := (bU i).val
  let vW (i : Fin (Module.finrank F W₀)) : E := (bW i).val
  have hD : Submodule.span F (Set.range vD) = D := basis_submodule_span D bD
  have hU : Submodule.span F (Set.range vU) = U₀ := basis_submodule_span U₀ bU
  have hW : Submodule.span F (Set.range vW) = W₀ := basis_submodule_span W₀ bW
  have hiD : LinearIndependent F vD := bD.linearIndependent.map' D.subtype D.ker_subtype
  have hiU : LinearIndependent F vU := bU.linearIndependent.map' U₀.subtype U₀.ker_subtype
  have hiW : LinearIndependent F vW := bW.linearIndependent.map' W₀.subtype W₀.ker_subtype
  have hDU : Submodule.span F (Set.range (Sum.elim vD vU)) = U := by
    rw [span_sumElim, hD, hU]
    exact hp.2.2.1
  have hDW : Submodule.span F (Set.range (Sum.elim vD vW)) = W := by
    rw [span_sumElim, hD, hW]
    exact hp.2.2.2.1
  have hiDU := hiD.sum_type hiU (by rw [hD, hU]; exact hp.2.2.2.2.1)
  let vv := Sum.elim (Sum.elim vD vU) vW
  have hi : LinearIndependent F vv := hiDU.sum_type hiW (by rw [hDU, hW]; exact hp.2.2.2.2.2)
  let b := Module.Basis.sumExtend hi
  have he (i : _) : b (Sum.inl i) = vv i := sumExtend_apply_inl hi i
  refine {
    common := Module.finrank F D
    left := Module.finrank F U₀
    right := Module.finrank F W₀
    extra := Module.Basis.sumExtendIndex hi
    basis := b
    common_dim := rfl
    left_dim := Submodule.finrank_mono hp.1
    right_dim := Submodule.finrank_mono hp.2.1
    common_span := ?_
    left_span := ?_
    right_span := ?_ }
  · simpa only [he, vv, Sum.elim_inl] using hD
  · simpa only [he, vv, Sum.elim_inl] using hDU
  · simpa only [he, vv, Sum.elim_inl, Sum.elim_inr] using hDW

end Papers.LowTotalDegree.BCSHalting.JointCoordinateBasis
