module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovBaseVariableCells
public import Papers.LowTotalDegree.BCSHalting.EJKassabovMassTransfer
public import Papers.LowTotalDegree.BCSHalting.EJKassabovScalars
import Mathlib.Tactic

/-! The four valuation-cell masses for the two-coordinate relative estimate.
The transportation bounds use pairwise disjoint image subspaces, with the
variable selected by the first nonzero degree of the unchanged coordinate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovBaseMass

open EJKassabovCylinder EJKassabovCylinderEvents EJKassabovCylinderShears
open EJKassabovConcreteCylinders EJKassabovBaseCells EJKassabovBaseVariableCells
open EJKassabovValuationCells EJKassabovCellPartition EJKassabovEventMass
open EJKassabovMassTransfer EJKassabovRectangularAction EJKassabovMonomials
open CorrectedCodeMatrixAction HilbertSubgroupProjection
open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem single_transport (P W : Submodule ℝ H) [P.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (T : H ≃ₗᵢ[ℝ] H)
    (hMap : P.map T.toLinearEquiv.toLinearMap ≤ W) (v : H) (δ : ℝ)
    (hδ : 0 ≤ δ) (hMove : ‖T v - v‖ ≤ δ) :
    ‖P.starProjection v‖ ≤ ‖W.starProjection v‖ + δ := by
  let Q := P.map T.toLinearEquiv.toLinearMap
  let : Q.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.map_linearIsometryEquiv P T
  have orth (x y : Unit) (hne : x ≠ y) : Q ≤ Qᗮ := (hne (Subsingleton.elim _ _)).elim
  have h := transport_mass (fun _ : Unit => P) (fun _ => Q) W (fun _ => T)
    (fun _ => rfl) orth (fun _ => hMap) v δ hδ (fun _ => hMove)
  simpa only [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, Real.sqrt_one, one_mul,
    Real.sqrt_sq (norm_nonneg _)] using h

variable {X : Type} [Fintype X]

abbrev normEvent (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ)
    (s : Finset (Code X (N + 1))) (v : H) : ℝ :=
  letI := event_hasProjection _ (involutive_observables U (N + 1))
    (commute_observables U (N + 1)) s
  ‖(event (observables U (N + 1)) s).starProjection v‖

theorem mass_as_sq (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ)
    (s : Finset (Code X (N + 1))) (v : H) :
    mass (observables U (N + 1)) s v = normEvent U N s v ^ 2 :=
  mass_eq_norm_event _ (involutive_observables U _) (commute_observables U _) s v

theorem event_mono {n : ℕ} (E : Fin n → H ≃ₗᵢ[ℝ] H) :
    Monotone (event E) := by
  intro s t h
  apply iSup_le
  intro r
  exact eigen_le_event E (h r.property)

theorem sqrt_pair_mass (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ)
    (s t : Finset (Code X (N + 1))) (h : Disjoint s t) (v : H) :
    Real.sqrt (normEvent U N s v ^ 2 + normEvent U N t v ^ 2) =
      normEvent U N (s ∪ t) v := by
  rw [← mass_as_sq, ← mass_as_sq, ← mass_disjoint_union _ _ _ _ h, mass_as_sq]
  exact Real.sqrt_sq (norm_nonneg _)

theorem unit_mass_A (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ)
    (v : H) (δ : ℝ) (hδ : 0 ≤ δ) (hMove : ‖firstUnit U v - v‖ ≤ δ) :
    normEvent U N (AEvent N) v ≤ normEvent U N (BEvent N) v + δ := by
  let := event_hasProjection _ (involutive_observables U (N + 1))
    (commute_observables U (N + 1)) (AEvent N)
  let := event_hasProjection _ (involutive_observables U (N + 1))
    (commute_observables U (N + 1)) (BEvent N)
  exact single_transport _ _ _ (unit_A_to_B U N) v δ hδ hMove

theorem unit_mass_C (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ)
    (v : H) (δ : ℝ) (hδ : 0 ≤ δ) (hMove : ‖secondUnit U v - v‖ ≤ δ) :
    normEvent U N (CEvent N) v ≤ normEvent U N (BEvent N) v + δ := by
  let := event_hasProjection _ (involutive_observables U (N + 1))
    (commute_observables U (N + 1)) (CEvent N)
  let := event_hasProjection _ (involutive_observables U (N + 1))
    (commute_observables U (N + 1)) (BEvent N)
  exact single_transport _ _ _ (unit_C_to_B U N) v δ hδ hMove

theorem variable_mass_transfer [Nonempty X]
    (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ) (i j : Fin 2) (hij : i ≠ j)
    (v : H) (δ : ℝ) (hδ : 0 ≤ δ) (hMove : ∀ x : X, ‖variableUnit U i j hij x v - v‖ ≤ δ) :
    normEvent U N (viewedA N i j ∪ viewedB N i j) v ≤
      normEvent U N (viewedC N i j ∪ viewedD N i j) v + Real.sqrt (Fintype.card X) * δ := by
  classical
  let E := observables U (N + 1)
  let hI := involutive_observables U (N + 1)
  let hC := commute_observables U (N + 1)
  let P (x : X) := event E (source N i j x)
  let T := variableUnit U i j hij
  let Q (x : X) := (P x).map (T x).toLinearEquiv.toLinearMap
  let s := viewedC (X := X) N i j ∪ viewedD N i j
  let W := event E s
  let (x : X) : (P x).HasOrthogonalProjection := event_hasProjection E hI hC _
  let (x : X) : (Q x).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.map_linearIsometryEquiv (P x) (T x)
  let : W.HasOrthogonalProjection := event_hasProjection E hI hC s
  have ht (x : X) : Q x ≤ event E (target N i j x) := source_map_le_target U N i j hij x
  have hOrth (x y : X) (hxy : x ≠ y) : Q x ≤ (Q y)ᗮ :=
    (ht x).trans ((event_orthogonal_event E (target_disjoint (N := N) (i := i) (j := j)
      hxy)).trans (Submodule.orthogonal_le (ht y)))
  have hW (x : X) : Q x ≤ W := (ht x).trans (event_mono E (target_subset N i j x))
  have h := transport_mass P Q W T (fun _ => rfl) hOrth hW v δ hδ hMove
  change Real.sqrt (∑ x : X, normEvent U N (source N i j x) v ^ 2) ≤
    normEvent U N s v + Real.sqrt (Fintype.card X) * δ at h
  have hs : (∑ x : X, normEvent U N (source N i j x) v ^ 2) =
      normEvent U N (viewedA N i j ∪ viewedB N i j) v ^ 2 := by
    simp_rw [← mass_as_sq]
    rw [← source_union]
    symm
    exact Finset.sum_biUnion (fun x _ y _ hxy => source_disjoint hxy)
  rw [hs, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

def emptyIndex (N : ℕ) (i : Fin 2) :
    Fin (Fintype.card (Positions (Fin 2) Unit X (N + 1))) :=
  (indexEquiv (N + 1)).symm (i, (), ⟨[], by simp⟩)

theorem D_event_flags (N : ℕ) :
    DEvent (X := X) N = flag (emptyIndex N 0) ∪ flag (emptyIndex N 1) := by
  classical
  ext r
  have hf (b : Bool) : bit b ≠ 0 ↔ b = true := by cases b <;> decide
  simp only [DEvent, flag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [cellD, pair, pad, decodeLabel, emptyIndex, hf]

theorem constant_mass (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ)
    (v : H) (δ : ℝ) (hδ : 0 ≤ δ)
    (hMove : ∀ i : Fin 2, ‖U (translation i () ([] : List X)) v - v‖ ≤ δ) :
    normEvent U N (DEvent N) v ≤ δ := by
  have he (i : Fin 2) : observables U (N + 1) (emptyIndex N i) =
      U (translation i () ([] : List X)) := by simp [observables, emptyIndex]
  have h := constant_cell_mass_le (observables U (N + 1)) (involutive_observables U _)
    (commute_observables U _) (emptyIndex N 0) (emptyIndex N 1) v δ
    (by rw [he]; exact hMove 0) (by rw [he]; exact hMove 1)
  rw [← D_event_flags, mass_as_sq] at h
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hδ
  nlinarith only [h, sq_nonneg δ]

end Papers.LowTotalDegree.BCSHalting.EJKassabovBaseMass
