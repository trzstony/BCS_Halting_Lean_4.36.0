import ActualSelectedCenter

set_option autoImplicit false

/-! The selected first-block subgroup normalizes the center as soon as
the exact corner group relations put it in the normalizer of H and make
it commute with the auxiliary generators. A central H element belongs
to the actual selected center. -/
namespace HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open LocalCenterNormalizer

variable {R : Type} [Ring R]

def unitCentralizer (H : Subgroup Rˣ) : Subring R :=
  Subring.centralizer ((fun u : Rˣ => (u : R)) '' (H : Set Rˣ))

theorem mem_unitCentralizer {H : Subgroup Rˣ} {x : R} :
    x ∈ unitCentralizer H ↔ ∀ u ∈ H, Commute (u : R) x := by
  rw [unitCentralizer, Subring.mem_centralizer_iff]
  constructor
  · intro h u hu
    exact h (u : R) (Set.mem_image_of_mem (fun u : Rˣ => (u : R)) hu)
  · rintro h y ⟨u,hu,hy⟩
    rw [← hy]
    exact h u hu

theorem unitCentralizer_closure (s : Set Rˣ) (x : R) :
    x ∈ unitCentralizer (Subgroup.closure s) ↔ ∀ u ∈ s, Commute (u : R) x := by
  rw [mem_unitCentralizer]
  constructor
  · exact fun h u hu => h u (Subgroup.subset_closure hu)
  · intro h u hu
    induction hu using Subgroup.closure_induction with
    | mem u hu => exact h u hu
    | one => exact Commute.one_left x
    | mul u v _ _ hu hv => exact hu.mul_left hv
    | inv u _ hu => exact hu.units_inv_left

theorem unitCentralizer_normalized (H : Subgroup Rˣ)
    (u : (Subgroup.normalizer (H : Set Rˣ))) :
    Set.MapsTo (TracialQuotientAction.inner u.val) (unitCentralizer H) (unitCentralizer H) := by
  intro x hx
  have hx' := mem_unitCentralizer.mp hx
  apply mem_unitCentralizer.mpr
  intro v hv
  let f := TracialQuotientAction.inner u.val
  have hInv := (Subgroup.normalizer (H : Set Rˣ)).inv_mem u.property
  have hm : u.val⁻¹ * v * u.val ∈ H := by
    have hg := (Subgroup.mem_normalizer_iff.mp hInv v).mp hv
    simpa only [inv_inv] using hg
  have hc := (hx' _ hm).map f
  have he : f ((u.val⁻¹ * v * u.val : Rˣ) : R) = (v : R) := by
    change (u.val : R) * ↑(u.val⁻¹ * v * u.val : Rˣ) * (↑u.val⁻¹ : R) = _
    simp only [Units.val_mul, mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, mul_one]
  change Commute (v : R) (f x)
  rwa [he] at hc

theorem unitCenter_normalized (H : Subgroup Rˣ) (u : Subgroup.normalizer (H : Set Rˣ)) :
    Set.MapsTo (TracialQuotientAction.inner u.val) (centerIn (unitCentralizer H))
      (centerIn (unitCentralizer H)) := by
  apply maps_center _ _ (unitCentralizer_normalized H u)
  exact unitCentralizer_normalized H u⁻¹

/-- In particular this applies to each central corner sign in H that
commutes with the auxiliary group: use the subgroup generated jointly. -/
theorem element_of_group_in_center (H : Subgroup Rˣ) (z : Rˣ) (hz : z ∈ H)
    (h : ∀ g ∈ H, Commute (g : R) (z : R)) :
    (z : R) ∈ centerIn (unitCentralizer H) :=
  ⟨mem_unitCentralizer.mpr h, fun _ hx => (mem_unitCentralizer.mp hx) z hz⟩


section ActualSlices

open Filter Matrix CornerBasisTransfer CornerWordTransport TracialMatrixQuotient
open TracialQuotientAction

variable {I S : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
variable {Q : ∀ i, Matrix (I i) (I i) ℂ} (B : ∀ i, CornerCoordinates (Q i))
variable (V : ∀ i, S i → CornerUnitary (Q i)) (l : Filter ℕ)

local notation "d" => cutDim B
local notation "Rq" => RingQuotient d l

noncomputable def sectionUnit (s : ∀ i, S i) : Rqˣ :=
  embedUnits d l (TracialUnitaryQuotient.q l d (fun i => cornerUnitary (B i) (V i (s i))))

theorem actual_relativeCommutant_unitCentralizer :
    relativeCommutant B V l = unitCentralizer (Subgroup.closure (Set.range (sectionUnit B V l))) := by
  apply SetLike.ext
  intro x
  rw [mem_relativeCommutant, unitCentralizer_closure]
  constructor
  · rintro h u ⟨s,rfl⟩
    exact h s
  · intro h s
    exact h (sectionUnit B V l s) (Set.mem_range_self _)

/-- Exact corner normalizer and center membership, with the group
identified by its actual auxiliary and H-root sections. -/
theorem actual_selected_group_center
    (H : Subgroup Rqˣ) (hH : H = Subgroup.closure (Set.range (sectionUnit B V l))) :
    (∀ u : Subgroup.normalizer (H : Set Rqˣ), Set.MapsTo (inner u.val)
      (centerIn (relativeCommutant B V l)) (centerIn (relativeCommutant B V l))) ∧
    ∀ z ∈ H, (∀ g ∈ H, Commute (g : Rq) (z : Rq)) →
      (z : Rq) ∈ centerIn (relativeCommutant B V l) := by
  rw [actual_relativeCommutant_unitCentralizer, ← hH]
  exact ⟨unitCenter_normalized H, fun z hz h => element_of_group_in_center H z hz h⟩

end ActualSlices

end HaltingLCS.ActualSelectedBlock
