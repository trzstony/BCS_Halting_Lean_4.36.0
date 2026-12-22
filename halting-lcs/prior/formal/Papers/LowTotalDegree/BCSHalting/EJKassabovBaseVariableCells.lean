module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovBaseCells
import Mathlib.Tactic

/-! Concrete variable-shear transport of the two-coordinate
valuation cells. Only degrees through the first live degree
are tested; the selected variable is read on the unchanged
coordinate, so the image cells for different choices are disjoint. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovBaseVariableCells

open EJKassabovCylinder EJKassabovCylinderEvents EJKassabovCylinderShears
open EJKassabovConcreteCylinders EJKassabovBaseCells EJKassabovValuationCells
open EJKassabovDualOrder EJKassabovCellPartition EJKassabovMonomials
open EJKassabovRectangularAction EJKassabovUnitCylinderShears
open CorrectedCodeMatrixAction HilbertSubgroupProjection

variable {X : Type} [Fintype X] [Nonempty X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def viewedPair (N : ℕ) (i j : Fin 2) (r : BinaryCharacter X N) : Pair X :=
  (pad N r j, pad N r i)

def source (N : ℕ) (i j : Fin 2) (x : X) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter fun r =>
    let p := viewedPair (N + 1) i j (decodeLabel _ r)
    ∃ m, m + 1 ≤ N ∧ (cellA p (m + 1) ∨ cellB p (m + 1)) ∧ chosenHead p.2 m = x

def target (N : ℕ) (i j : Fin 2) (x : X) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter fun r =>
    let p := viewedPair (N + 1) i j (decodeLabel _ r)
    (finiteC N p ∨ cellD p) ∧
      ∃ m, m + 1 ≤ N ∧ firstDegree p.2 (m + 1) ∧ chosenHead p.2 m = x

theorem target_disjoint {N : ℕ} {i j : Fin 2} {x y : X} (hxy : x ≠ y) :
    Disjoint (target N i j x) (target N i j y) := by
  classical
  rw [Finset.disjoint_left]
  intro r hx hy
  unfold target at hx hy
  rw [Finset.mem_filter] at hx hy
  obtain ⟨_, _, m, _, hm, hmx⟩ := hx
  obtain ⟨_, _, k, _, hk, hky⟩ := hy
  have he := firstDegree_unique hm hk
  have hm' : m = k := by omega
  exact hxy (hmx.symm.trans (hm' ▸ hky))

theorem source_disjoint {N : ℕ} {i j : Fin 2} {x y : X} (hxy : x ≠ y) :
    Disjoint (source N i j x) (source N i j y) := by
  classical
  rw [Finset.disjoint_left]
  intro r hx hy
  unfold source at hx hy
  rw [Finset.mem_filter] at hx hy
  obtain ⟨_, m, _, hm, hmx⟩ := hx
  obtain ⟨_, k, _, hk, hky⟩ := hy
  have hc {p : Pair X} {t : ℕ} (h : cellA p t ∨ cellB p t) : firstDegree p.2 t :=
    h.elim (fun ha => ha.2.2) (fun hb => hb.2.2)
  have he := firstDegree_unique (hc hm) (hc hk)
  have hm' : m = k := by omega
  exact hxy (hmx.symm.trans (hm' ▸ hky))

def viewedA (N : ℕ) (i j : Fin 2) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter (fun r => finiteA N (viewedPair (N + 1) i j (decodeLabel _ r)))

def viewedB (N : ℕ) (i j : Fin 2) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter (fun r => finiteB N (viewedPair (N + 1) i j (decodeLabel _ r)))

def viewedC (N : ℕ) (i j : Fin 2) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter (fun r => finiteC N (viewedPair (N + 1) i j (decodeLabel _ r)))

def viewedD (N : ℕ) (i j : Fin 2) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter (fun r => cellD (viewedPair (N + 1) i j (decodeLabel _ r)))

theorem source_union (N : ℕ) (i j : Fin 2) :
    Finset.univ.biUnion (source (X := X) N i j) = viewedA N i j ∪ viewedB N i j := by
  classical
  ext r
  rw [Finset.mem_biUnion, Finset.mem_union]
  unfold source viewedA viewedB
  simp only [Finset.mem_univ, true_and, Finset.mem_filter]
  let p := viewedPair (N + 1) i j (decodeLabel (N + 1) r)
  constructor
  · rintro ⟨x, m, hm, ha | hb, _⟩
    · exact Or.inl ⟨m + 1, hm, ha⟩
    · exact Or.inr ⟨m + 1, hm, hb⟩
  · intro h
    obtain ⟨k, hk, hc⟩ : ∃ m ≤ N, cellA p m ∨ cellB p m := by
      rcases h with ⟨m, hm, ha⟩ | ⟨m, hm, hb⟩
      · exact ⟨m, hm, Or.inl ha⟩
      · exact ⟨m, hm, Or.inr hb⟩
    have hk0 := hc.elim (fun ha => ha.1) (fun hb => hb.1)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    exact ⟨chosenHead p.2 m, m, hk, hc, rfl⟩

theorem target_subset (N : ℕ) (i j : Fin 2) (x : X) :
    target N i j x ⊆ viewedC N i j ∪ viewedD N i j := by
  classical
  intro r hr
  rw [Finset.mem_union]
  unfold target at hr
  unfold viewedC viewedD
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact hr.1

def variableUnit (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (i j : Fin 2) (hij : i ≠ j) (x : X) :
    H ≃ₗᵢ[ℝ] H :=
  U (root (Sum.inl (β := Unit) i) (Sum.inl j) (Sum.inl_injective.ne hij)
    (FreeAlgebra.ι (ZMod 2) x))

set_option maxHeartbeats 800000 in
-- The covariance is stated with actual monomial matrices at a finite cutoff.
theorem source_map_le_target (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H)
    (N : ℕ) (i j : Fin 2) (hij : i ≠ j) (x : X) :
    (event (observables U (N + 1)) (source N i j x)).map
        (variableUnit U i j hij x).toLinearEquiv.toLinearMap ≤
      event (observables U (N + 1)) (target N i j x) := by
  classical
  unfold event at ⊢
  rw [Submodule.map_iSup]
  apply iSup_le
  intro r
  rintro _ ⟨v, hv, rfl⟩
  let f := decodeLabel (N + 1) r.val
  let p := viewedPair (N + 1) i j f
  let g : EL (Fin 2) Unit X := root (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij)
    (FreeAlgebra.ι (ZMod 2) x)
  have hSrc := r.property
  unfold source at hSrc
  rw [Finset.mem_filter] at hSrc
  obtain ⟨_, m, hm, hCell, hx⟩ := hSrc
  change cellA p (m + 1) ∨ cellB p (m + 1) at hCell
  change chosenHead p.2 m = x at hx
  have hf := (hasCharacter_iff_eig U _ f v).2 (by rwa [encode_decode_label])
  have hSmall := row_character_shear U i j hij x N f v hf
  have hUnchanged (w : WordsBelow X (N + 1)) :
      U (translation i () w.val) (U g v) = sign (f i () w) • U g v := by
    have hs := row_shear_single_away i j i hij hij.symm ()
      (FreeAlgebra.ι (ZMod 2) x) (monomial w.val)
    change g * translation i () w.val * g⁻¹ = translation i () w.val at hs
    have he : translation i () w.val * g = g * translation i () w.val := by
      calc
        _ = (g * translation i () w.val * g⁻¹) * g := by rw [hs]
        _ = _ := by group
    rw [← act_mul, he, act_mul, hf i () w, map_smul]
  change U g v ∈ event (observables U (N + 1)) (target N i j x)
  apply concrete_mem_event_of_partial_labels U _ _ _
  intro r' hr'
  let f' := decodeLabel (N + 1) r'
  let q := viewedPair (N + 1) i j f'
  by_cases hSame : ∀ w : WordsBelow X (N + 1), f' i () w = f i () w
  · by_cases hNew : ∀ w : WordsBelow X (m + 1), f' j () (takeMore (by omega) w) = (
        f j () (takeMore (by omega) w) ^^ f i () (prefixMore x (takeMore (by omega) w)))
    · exfalso
      apply hr'
      unfold target
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (finiteC N q ∨ cellD q) ∧
        ∃ k, k + 1 ≤ N ∧ firstDegree q.2 (k + 1) ∧ chosenHead q.2 k = x
      have hOld : firstDegree p.2 (m + 1) := hCell.elim (fun h => h.2.2) (fun h => h.2.2)
      have hSide : q.2 = p.2 := by
        funext w
        by_cases hw : w.length < N + 1
        · simp only [q, p, viewedPair, pad, dite_eq_left hw, hSame]
        · simp only [q, p, viewedPair, pad, dite_eq_right hw]
      refine ⟨?_, m, hm, hSide.symm ▸ hOld, hSide.symm ▸ hx⟩
      have ha : vanishesBelow p.1 (m + 1) := hCell.elim
        (fun h w hw => h.2.1 w (by omega)) (fun h => h.2.1.1)
      have hShr := shear_chosen_firstDegree p m ha hOld
      rw [hx] at hShr
      have hLow (w : List X) (hw : w.length ≤ m) : (shearFirst x p).1 w = q.1 w := by
        have hw' : w.length < m + 1 := by omega
        have hN : w.length < N + 1 := by omega
        have hX : (x :: w).length < N + 1 := by simp only [List.length_cons]; omega
        have he := congrArg bit (hNew ⟨w, hw'⟩)
        rw [bit_xor] at he
        simpa only [shearFirst, leftShift, Pi.add_apply, p, q, viewedPair, pad, dite_eq_left hN,
          dite_eq_left hX, prefixMore, takeMore] using he.symm
      have hNewDeg := one_slot_degree_determined hLow hShr
      by_cases h0 : m = 0
      · exact Or.inr (Or.inl ((firstDegree_zero_iff _).1 (h0 ▸ hNewDeg)))
      · exact Or.inl ⟨m, by omega, Nat.pos_of_ne_zero h0, hSide.symm ▸ hOld.1, hNewDeg⟩
    · push Not at hNew
      obtain ⟨w, hw⟩ := hNew
      refine ⟨j, (), takeMore (by omega) w, _, hw, ?_⟩
      have h := hSmall j () (takeMore (show m + 1 ≤ N from hm) w)
      change U (translation j () w.val) (U g v) = _ at h
      simpa only [ite_true, ite_eq_left rfl, prefixMore, takeMore] using h
  · push Not at hSame
    obtain ⟨w, hw⟩ := hSame
    exact ⟨i, (), w, f i () w, hw, hUnchanged w⟩

end Papers.LowTotalDegree.BCSHalting.EJKassabovBaseVariableCells
