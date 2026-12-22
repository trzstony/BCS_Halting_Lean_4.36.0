module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovCellPartition
public import Papers.LowTotalDegree.BCSHalting.EJKassabovUnitCylinderShears
public import Papers.LowTotalDegree.BCSHalting.EJKassabovEventMass
import Mathlib.Tactic

/-! The two-coordinate valuation cells placed inside the actual
finite spectral cylinders of the 2×1 rectangular block. The unit
shear transforms the first strict cell into the equal-degree cell. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovBaseCells

open EJKassabovCylinder EJKassabovCylinderEvents EJKassabovConcreteCylinders
open EJKassabovUnitCylinderShears EJKassabovCellPartition EJKassabovValuationCells
open EJKassabovDualOrder
open CorrectedCodeMatrixAction

variable {X : Type} [Fintype X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open EJKassabovCylinderShears (RingA EL HasCharacter)

abbrev BinaryCharacter (X : Type) (n : ℕ) :=
  EJKassabovCylinderShears.Character (Fin 2) Unit X n

abbrev Code (X : Type) [Fintype X] (n : ℕ) :=
  Fin (Fintype.card (Positions (Fin 2) Unit X n)) → Bool

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

def pad (N : ℕ) (r : BinaryCharacter X N) (i : Fin 2) (w : List X) : ZMod 2 :=
  if hw : w.length < N then bit (r i () ⟨w, hw⟩) else 0

def pair (N : ℕ) (r : BinaryCharacter X N) : Pair X :=
  (pad N r 0, pad N r 1)

def AEvent (N : ℕ) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter (fun r => finiteA N (pair (N + 1) (decodeLabel _ r)))

def BEvent (N : ℕ) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter (fun r => finiteB N (pair (N + 1) (decodeLabel _ r)))

def CEvent (N : ℕ) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter (fun r => finiteC N (pair (N + 1) (decodeLabel _ r)))

def DEvent (N : ℕ) : Finset (Code X (N + 1)) := by
  classical
  exact Finset.univ.filter (fun r => cellD (pair (N + 1) (decodeLabel _ r)))

theorem decode_encode_label (N : ℕ) (r : BinaryCharacter X N) :
    decodeLabel N (encodeLabel N r) = r := by
  funext i j w
  simp [decodeLabel, encodeLabel]

theorem encode_decode_label (N : ℕ) (r : Code X N) :
    encodeLabel N (decodeLabel N r) = r := by
  funext k
  simp [encodeLabel, decodeLabel]

def unitFirst (n : ℕ) (r : BinaryCharacter X n) : BinaryCharacter X n :=
  fun k j w => if k = 0 then r k j w ^^ r 1 j w else r k j w

def unitSecond (n : ℕ) (r : BinaryCharacter X n) : BinaryCharacter X n :=
  fun k j w => if k = 1 then r k j w ^^ r 0 j w else r k j w

omit [Fintype X] in
theorem unitFirst_pad (n : ℕ) (r : BinaryCharacter X n) :
    pair n (unitFirst n r) = unitShearFirst (pair n r) := by
  apply Prod.ext
  · funext w
    by_cases hw : w.length < n
    · simp [pair, pad, unitShearFirst, unitFirst, hw, bit_xor]
    · simp [pair, pad, unitShearFirst, hw]
  · funext w
    by_cases hw : w.length < n <;> simp [pair, pad, unitShearFirst, unitFirst, hw]

omit [Fintype X] in
theorem unitSecond_pad (n : ℕ) (r : BinaryCharacter X n) :
    pair n (unitSecond n r) =
      ((pair n r).1, (pair n r).2 + (pair n r).1) := by
  apply Prod.ext
  · funext w
    by_cases hw : w.length < n <;> simp [pair, pad, unitSecond, hw]
  · funext w
    by_cases hw : w.length < n
    · simp [pair, pad, unitSecond, hw, bit_xor]
    · simp [pair, pad, hw]

def firstUnit (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) : H ≃ₗᵢ[ℝ] H :=
  U (root (Sum.inl (β := Unit) (1 : Fin 2)) (Sum.inl 0) (by decide) 1)

def secondUnit (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) : H ≃ₗᵢ[ℝ] H :=
  U (root (Sum.inl (β := Unit) (0 : Fin 2)) (Sum.inl 1) (by decide) 1)

theorem unit_A_to_B (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ) :
    (event (observables U (N + 1)) (AEvent N)).map (firstUnit U).toLinearEquiv.toLinearMap ≤
      event (observables U (N + 1)) (BEvent N) := by
  classical
  unfold event at ⊢
  rw [Submodule.map_iSup]
  apply iSup_le
  intro r
  rintro z ⟨w, hw, rfl⟩
  let f := decodeLabel (N + 1) r.val
  have hw' : w ∈ eig (observables U (N + 1)) (encodeLabel (N + 1) f) := by
    rwa [encode_decode_label]
  have hChar := (hasCharacter_iff_eig U _ f w).2 hw'
  have hOut := row_character_unit_shear U (1 : Fin 2) 0 (by decide) (N + 1) f w hChar
  have hOut' : HasCharacter U (N + 1) (unitFirst (N + 1) f) (firstUnit U w) := hOut
  let q := encodeLabel (N + 1) (unitFirst (N + 1) f)
  have hr : finiteA N (pair (N + 1) f) := by
    have hh := r.property
    unfold AEvent at hh
    rw [Finset.mem_filter] at hh
    exact hh.2
  have hq : q ∈ BEvent N := by
    unfold BEvent
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change finiteB N (pair (N + 1) (decodeLabel (N + 1) (encodeLabel _ _)))
    rw [decode_encode_label, unitFirst_pad]
    obtain ⟨m, hm, hr⟩ := hr
    exact ⟨m, hm, unitShear_A_to_B hr⟩
  apply (le_iSup (fun s : BEvent N => eig (observables U (N + 1)) s.val) ⟨q, hq⟩)
  exact (hasCharacter_iff_eig U _ _ _).1 hOut'

theorem unit_C_to_B (U : EL (Fin 2) Unit X →* H ≃ₗᵢ[ℝ] H) (N : ℕ) :
    (event (observables U (N + 1)) (CEvent N)).map (secondUnit U).toLinearEquiv.toLinearMap ≤
      event (observables U (N + 1)) (BEvent N) := by
  classical
  unfold event at ⊢
  rw [Submodule.map_iSup]
  apply iSup_le
  intro r
  rintro z ⟨w, hw, rfl⟩
  let f := decodeLabel (N + 1) r.val
  have hw' : w ∈ eig (observables U (N + 1)) (encodeLabel (N + 1) f) := by
    rwa [encode_decode_label]
  have hChar := (hasCharacter_iff_eig U _ f w).2 hw'
  have hOut := row_character_unit_shear U (0 : Fin 2) 1 (by decide) (N + 1) f w hChar
  have hOut' : HasCharacter U (N + 1) (unitSecond (N + 1) f) (secondUnit U w) := hOut
  let q := encodeLabel (N + 1) (unitSecond (N + 1) f)
  have hr : finiteC N (pair (N + 1) f) := by
    have hh := r.property
    unfold CEvent at hh
    rw [Finset.mem_filter] at hh
    exact hh.2
  have hq : q ∈ BEvent N := by
    unfold BEvent
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change finiteB N (pair (N + 1) (decodeLabel (N + 1) (encodeLabel _ _)))
    rw [decode_encode_label, unitSecond_pad]
    obtain ⟨m, hm, hr⟩ := hr
    exact ⟨m, hm, hr.1, hr.2.2, add_firstDegree_of_higher hr.2.1 hr.2.2⟩
  apply (le_iSup (fun s : BEvent N => eig (observables U (N + 1)) s.val) ⟨q, hq⟩)
  exact (hasCharacter_iff_eig U _ _ _).1 hOut'

end Papers.LowTotalDegree.BCSHalting.EJKassabovBaseCells
