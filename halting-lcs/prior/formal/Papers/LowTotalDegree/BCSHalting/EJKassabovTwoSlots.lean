module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovBaseMass
import Mathlib.Tactic

/-! Kassabov's two-coordinate estimate for the genuine vertical
rectangular subgroup. The spectral-measure argument is replaced by a
uniform finite-cylinder estimate and strong convergence of projections. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovTwoSlots

open EJKassabovCylinder EJKassabovCylinderEvents EJKassabovCylinderShears
open EJKassabovConcreteCylinders EJKassabovBaseCells EJKassabovBaseVariableCells
open EJKassabovDualOrder EJKassabovValuationCells EJKassabovCellPartition
open EJKassabovEventMass EJKassabovBaseMass EJKassabovRectangularAction EJKassabovMonomials
open EJKassabovScalars CorrectedCodeMatrixAction HilbertSubgroupProjection
open scoped BigOperators Topology

variable {X : Type} [Fintype X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def zeroCode (N : ℕ) : Code X (N + 1) := fun _ => false

def live (N : ℕ) : Finset (Code X (N + 1)) := Finset.univ \ {zeroCode N}

theorem zero_iff (N : ℕ) (r : Code X (N + 1)) :
    cellZero (pair (N + 1) (decodeLabel (N + 1) r)) N ↔ r = zeroCode N := by
  classical
  have hf (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> decide
  constructor
  · intro h
    funext k
    rcases hidx : indexEquiv (N + 1) k with ⟨i, j, w⟩
    have hk : k = (indexEquiv (N + 1)).symm (i, j, w) := by
      apply (indexEquiv (N + 1)).injective
      simpa only [Equiv.apply_symm_apply] using hidx
    cases j
    have hh : (decodeLabel (N + 1) r) i () w = false := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
      rcases hi with rfl | rfl
      · apply (hf _).1
        simpa only [pair, pad, dite_eq_left w.property] using h.1 w.val w.property
      · apply (hf _).1
        simpa only [pair, pad, dite_eq_left w.property] using h.2 w.val w.property
    rw [hk]
    exact hh
  · rintro rfl
    exact ⟨fun w hw => by simp [pair, pad, decodeLabel, zeroCode, bit, hw],
      fun w hw => by simp [pair, pad, decodeLabel, zeroCode, bit, hw]⟩

theorem live_eq (N : ℕ) : live (X := X) N =
    AEvent N ∪ (BEvent N ∪ (CEvent N ∪ DEvent N)) := by
  classical
  ext r
  simp only [live, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
    Finset.mem_union, AEvent, BEvent, CEvent, DEvent, Finset.mem_filter]
  rw [← zero_iff]
  exact ⟨nonzero_cells_cover, fun h hZ => h.elim (zero_not_finiteA hZ) fun h' =>
    h'.elim (zero_not_finiteB hZ) fun h'' =>
      h''.elim (zero_not_finiteC hZ) (zero_not_D hZ)⟩

theorem A_disjoint_BCD (N : ℕ) :
    Disjoint (AEvent (X := X) N) (BEvent N ∪ (CEvent N ∪ DEvent N)) := by
  classical
  rw [Finset.disjoint_left]
  intro _ ha h
  simp only [Finset.mem_union, AEvent, BEvent, CEvent, DEvent, Finset.mem_filter,
    Finset.mem_univ, true_and] at ha h
  obtain ⟨m, _, ha⟩ := ha
  rcases h with ⟨n, _, hb⟩ | ⟨n, _, hc⟩ | hd
  · exact A_not_B ha hb
  · exact A_not_C ha hc
  · exact A_not_D ha hd

theorem B_disjoint_CD (N : ℕ) :
    Disjoint (BEvent (X := X) N) (CEvent N ∪ DEvent N) := by
  classical
  rw [Finset.disjoint_left]
  intro _ hb h
  simp only [Finset.mem_union, BEvent, CEvent, DEvent, Finset.mem_filter,
    Finset.mem_univ, true_and] at hb h
  obtain ⟨m, _, hb⟩ := hb
  rcases h with ⟨n, _, hc⟩ | hd
  · exact C_not_B hc hb
  · exact B_not_D hb hd

theorem C_disjoint_D (N : ℕ) : Disjoint (CEvent (X := X) N) (DEvent N) := by
  classical
  rw [Finset.disjoint_left]
  intro _ hc hd
  simp only [CEvent, DEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hc hd
  obtain ⟨m, _, hc⟩ := hc
  exact C_not_D hc hd

private theorem AB_disjoint (N : ℕ) : Disjoint (AEvent (X := X) N) (BEvent N) :=
  (A_disjoint_BCD N).mono_right Finset.subset_union_left

private theorem CB_disjoint (N : ℕ) : Disjoint (CEvent (X := X) N) (BEvent N) :=
  ((B_disjoint_CD N).mono_right Finset.subset_union_left).symm

private theorem AD_disjoint (N : ℕ) : Disjoint (AEvent (X := X) N) (DEvent N) :=
  (A_disjoint_BCD N).mono_right (Finset.subset_union_right.trans Finset.subset_union_right)

theorem live_norm (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ) (v : H) :
    normEvent U N (live N) v = Real.sqrt (
      normEvent U N (AEvent N) v ^ 2 + normEvent U N (BEvent N) v ^ 2 +
      normEvent U N (CEvent N) v ^ 2 + normEvent U N (DEvent N) v ^ 2) := by
  have hS : normEvent U N (live N) v =
      Real.sqrt (normEvent U N (live N) v ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
  rw [hS]
  congr 1
  rw [← mass_as_sq, live_eq, mass_disjoint_union _ _ _ _ (A_disjoint_BCD N),
    mass_disjoint_union _ _ _ _ (B_disjoint_CD N),
    mass_disjoint_union _ _ _ _ (C_disjoint_D N)]
  simp only [mass_as_sq, add_assoc]

theorem swap_B (N : ℕ) : viewedB (X := X) N 0 1 = BEvent N := by
  classical
  ext r
  simp only [viewedB, BEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨m, hm, h0, h1, h2⟩ <;> exact ⟨m, hm, h0, h2, h1⟩

theorem swap_D (N : ℕ) : viewedD (X := X) N 0 1 = DEvent N := by
  classical
  ext r
  simp only [viewedD, DEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  exact or_comm

theorem cutoff_eq_eig [CompleteSpace H]
    (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ) :
    fixed U (EJKassabovCutoffLimit.cutoff (N + 1)) =
      eig (observables U (N + 1)) (zeroCode N) := by
  ext v
  rw [fixed_cutoff_iff_zero_label, hasCharacter_iff_eig]
  rfl

theorem live_projection [CompleteSpace H]
    (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ) (v : H) :
    ‖(fixed U (EJKassabovCutoffLimit.cutoff (N + 1)))ᗮ.starProjection v‖ =
      normEvent U N (live N) v := by
  classical
  let E := observables U (N + 1)
  let hI := involutive_observables U (N + 1)
  let hC := commute_observables U (N + 1)
  let K := fixed U (EJKassabovCutoffLimit.cutoff (N + 1))
  let P := event E (live N)
  let : P.HasOrthogonalProjection := event_hasProjection E hI hC _
  have he : K = eig E (zeroCode N) := cutoff_eq_eig U N
  have hle : P ≤ Kᗮ := by
    rw [he]
    apply iSup_le
    intro r
    exact eig_orthogonal E (fun hr =>
      (Finset.mem_sdiff.mp r.property).2 (Finset.mem_singleton.mpr hr))
  change ‖Kᗮ.starProjection v‖ = ‖P.starProjection v‖
  congr 1
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact hle (P.starProjection_apply_mem v)
  · apply K.le_orthogonal_orthogonal
    have hsum := Finset.sum_sdiff (f := fun r => component E r v)
      (Finset.subset_univ ({zeroCode N} : Finset (Code X (N + 1))))
    rw [sum_components, Finset.sum_singleton] at hsum
    have hproj : P.starProjection v = ∑ r ∈ live N, component E r v :=
      event_projection E hI hC _ _
    change (∑ r ∈ live N, component E r v) + component E (zeroCode N) v = v at hsum
    have hres : v - P.starProjection v = component E (zeroCode N) v := by
      rw [hproj, sub_eq_iff_eq_add, add_comm]
      exact hsum.symm
    rw [hres, he]
    exact component_mem_eig E hI hC _ _

/-- Exactly the unit and variable elementary tests; the statement is
alphabet-generic so the same bound can be pulled back along a root embedding. -/
def Tests {I : Type} [Fintype I] [DecidableEq I]
    (U : elementary I (RingA X) →* H ≃ₗᵢ[ℝ] H) (v : H) (δ : ℝ) : Prop :=
  ∀ i j : I, ∀ hij : i ≠ j,
    ‖U (root i j hij 1) v - v‖ ≤ δ ∧
    ∀ x : X, ‖U (root i j hij (FreeAlgebra.ι (ZMod 2) x)) v - v‖ ≤ δ

variable [Nonempty X]

theorem vertical_cutoff [CompleteSpace H] (hX : Fintype.card X = 3)
    (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (v : H) (δ : ℝ) (hδ : 0 ≤ δ)
    (hTest : Tests U v δ)
    (N : ℕ) :
    ‖(fixed U (EJKassabovCutoffLimit.cutoff (N + 1)))ᗮ.starProjection v‖ ≤ 16 * δ := by
  rw [live_projection, live_norm]
  have hA := unit_mass_A U N v δ hδ (hTest (Sum.inl 1) (Sum.inl 0) (by decide)).1
  have hC := unit_mass_C U N v δ hδ (hTest (Sum.inl 0) (Sum.inl 1) (by decide)).1
  have hD := constant_mass U N v δ hδ (fun i => by
    unfold translation
    rw [upper_single, monomial_nil]
    exact (hTest (Sum.inl i) (Sum.inr ()) (by simp)).1)
  have hAB := variable_mass_transfer U N 1 0 (by decide) v δ hδ
    (fun x => (hTest (Sum.inl 1) (Sum.inl 0) (by decide)).2 x)
  change normEvent U N (AEvent N ∪ BEvent N) v ≤
    normEvent U N (CEvent N ∪ DEvent N) v + Real.sqrt (Fintype.card X) * δ at hAB
  have hCB := variable_mass_transfer U N 0 1 (by decide) v δ hδ
    (fun x => (hTest (Sum.inl 0) (Sum.inl 1) (by decide)).2 x)
  rw [swap_B, swap_D] at hCB
  change normEvent U N (CEvent N ∪ BEvent N) v ≤
    normEvent U N (AEvent N ∪ DEvent N) v + Real.sqrt (Fintype.card X) * δ at hCB
  rw [hX] at hAB hCB
  rw [← sqrt_pair_mass U N _ _ (AB_disjoint N) v,
      ← sqrt_pair_mass U N _ _ (C_disjoint_D N) v] at hAB
  rw [← sqrt_pair_mass U N _ _ (CB_disjoint N) v,
      ← sqrt_pair_mass U N _ _ (AD_disjoint N) v] at hCB
  exact two_coordinate_mass _ _ _ _ δ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hδ hA hC hD hAB hCB

theorem vertical [CompleteSpace H] (hX : Fintype.card X = 3)
    (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (v : H) (δ : ℝ) (hδ : 0 ≤ δ)
    (hTest : Tests U v δ) :
    ‖(fixed U EJKassabovCutoffLimit.allTranslations)ᗮ.starProjection v‖ ≤ 16 * δ := by
  apply le_of_tendsto (EJKassabovCutoffLimit.cutoff_projection_tendsto U v).norm
  apply Filter.eventually_atTop.2
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact vertical_cutoff hX U v δ hδ hTest k

end Papers.LowTotalDegree.BCSHalting.EJKassabovTwoSlots
