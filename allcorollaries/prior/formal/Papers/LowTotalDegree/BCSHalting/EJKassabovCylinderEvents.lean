module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovCylinder
import Mathlib.Tactic

/-! A finite binary cylinder event is a subspace with an explicit
orthogonal projection. Disjoint events give orthogonal ranges even
when no completeness assumption is made on the ambient space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovCylinderEvents

open EJKassabovCylinder
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {n : ℕ} (E : Fin n → H ≃ₗᵢ[ℝ] H)

def eig (r : Fin n → Bool) : Submodule ℝ H where
  carrier := {x | ∀ j, E j x = sign (r j) • x}
  zero_mem' j := by simp
  add_mem' {x y} hx hy j := by simp only [map_add, smul_add, hx j, hy j]
  smul_mem' c x hx j := by
    change E j (c • x) = sign (r j) • (c • x)
    rw [map_smul, hx j, smul_comm c]

theorem eig_orthogonal {r s : Fin n → Bool} (hrs : r ≠ s) : eig E r ≤ (eig E s)ᗮ := by
  classical
  have hn : ∃ j, r j ≠ s j := by
    by_contra! h
    exact hrs (funext h)
  obtain ⟨j, hj⟩ := hn
  intro x hx
  apply (Submodule.mem_orthogonal _ _).2
  intro y hy
  have he := LinearIsometryEquiv.inner_map_map (E j) y x
  have hxj : E j x = sign (r j) • x := hx j
  have hyj : E j y = sign (s j) • y := hy j
  rw [hxj, hyj, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at he
  have hs : sign (s j) * sign (r j) = -1 := by
    cases hr : r j <;> cases hs : s j <;> simp_all [sign]
  rw [hs] at he
  linarith only [he]

def event (s : Finset (Fin n → Bool)) : Submodule ℝ H := ⨆ r : s, eig E r.val

theorem eigen_le_event {r : Fin n → Bool} {s : Finset (Fin n → Bool)} (h : r ∈ s) :
    eig E r ≤ event E s := by
  exact le_iSup (fun j : s => eig E j.val) ⟨r, h⟩

theorem eig_orthogonal_disjoint_event {r : Fin n → Bool} {s : Finset (Fin n → Bool)}
    (h : r ∉ s) :
    eig E r ≤ (event E s)ᗮ := by
  unfold event
  rw [← Submodule.iInf_orthogonal]
  apply le_iInf
  intro j
  exact eig_orthogonal E (fun e => h (e ▸ j.property))

theorem event_orthogonal_event {s t : Finset (Fin n → Bool)} (h : Disjoint s t) :
    event E s ≤ (event E t)ᗮ := by
  apply iSup_le
  intro r
  exact eig_orthogonal_disjoint_event E (fun hr => (Finset.disjoint_left.mp h) r.property hr)

variable (hI : ∀ j, Function.Involutive (E j))
variable (hC : ∀ i j x, E i (E j x) = E j (E i x))
include hI hC

theorem component_mem_eig (r : Fin n → Bool) (v : H) :
    component E r v ∈ eig E r := fun i => component_eigen E hI hC r v i

theorem event_sum_mem (s : Finset (Fin n → Bool)) (v : H) :
    ∑ r ∈ s, component E r v ∈ event E s :=
  (event E s).sum_mem fun _r hr => eigen_le_event E hr (component_mem_eig E hI hC _ _)

theorem event_sub_sum_mem_orthogonal (s : Finset (Fin n → Bool)) (v : H) :
    v - ∑ r ∈ s, component E r v ∈ (event E s)ᗮ := by
  classical
  have he := Finset.sum_sdiff (f := fun r => component E r v)
    (Finset.subset_univ s)
  rw [sum_components] at he
  have hf : v - ∑ r ∈ s, component E r v =
      ∑ r ∈ Finset.univ \ s, component E r v := by
    calc
      _ = (∑ r ∈ Finset.univ \ s, component E r v) + (∑ r ∈ s, component E r v) -
          (∑ r ∈ s, component E r v) :=
        congrArg (fun z => z - (∑ r ∈ s, component E r v)) he.symm
      _ = _ := add_sub_cancel_right _ _
  rw [hf]
  apply (event E s)ᗮ.sum_mem
  intro r hr
  exact eig_orthogonal_disjoint_event E (Finset.mem_sdiff.mp hr).2
    (component_mem_eig E hI hC _ _)

theorem event_hasProjection (s : Finset (Fin n → Bool)) : (event E s).HasOrthogonalProjection :=
  ⟨fun v => ⟨_, event_sum_mem E hI hC s v, event_sub_sum_mem_orthogonal E hI hC s v⟩⟩

theorem event_projection (s : Finset (Fin n → Bool)) (v : H) :
    letI := event_hasProjection E hI hC s
    (event E s).starProjection v = ∑ r ∈ s, component E r v := by
  let _ := event_hasProjection E hI hC s
  exact Submodule.eq_starProjection_of_mem_orthogonal
    (event_sum_mem E hI hC s v) (event_sub_sum_mem_orthogonal E hI hC s v)

/-- To show that a vector belongs to a finite cylinder event it
suffices to supply one incompatible tested sign for every label
outside the event. This permits shear transport to use only the
observables up to the first live degree of a given character. -/
theorem mem_event_of_incompatible_labels (s : Finset (Fin n → Bool)) (v : H)
    (h : ∀ r ∉ s, ∃ (j : Fin n) (b : Bool), r j ≠ b ∧ E j v = sign b • v) :
    v ∈ event E s := by
  classical
  have hzero (r : Fin n → Bool) (hr : r ∉ s) : component E r v = 0 := by
    obtain ⟨j, b, hne, hej⟩ := h r hr
    let w := component E r v
    have hw : w ∈ eig E r := component_mem_eig E hI hC r v
    have hy : E j w = sign (r j) • w := hw j
    have hf := LinearIsometryEquiv.inner_map_map (E j) v w
    rw [hej, hy, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at hf
    have hh : sign b * sign (r j) = -1 := by
      cases hrj : r j <;> cases b <;> simp_all [sign]
    rw [hh] at hf
    have hi : ⟪v, w⟫_ℝ = 0 := by linarith only [hf]
    have hnorm : ⟪v, w⟫_ℝ = ‖w‖ ^ 2 := by
      conv_lhs => lhs; rw [← sum_components E v]
      rw [sum_inner, Finset.sum_eq_single r]
      · exact real_inner_self_eq_norm_sq _
      · intro t _ ht
        exact components_orthogonal E hI hC t r ht _ _
      · exact fun hn => (hn (Finset.mem_univ r)).elim
    rw [hi, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hnorm
    exact hnorm
  have hsum : ∑ r ∈ s, component E r v = v := by
    have he := Finset.sum_sdiff (f := fun r => component E r v) (Finset.subset_univ s)
    rw [sum_components] at he
    have hnil : ∑ r ∈ Finset.univ \ s, component E r v = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      exact hzero r (Finset.mem_sdiff.mp hr).2
    rwa [hnil, zero_add] at he
  exact hsum ▸ event_sum_mem E hI hC s v

end Papers.LowTotalDegree.BCSHalting.EJKassabovCylinderEvents
