module

public import Papers.LowTotalDegree.BCSHalting.MatrixBlockTransport
public import Papers.LowTotalDegree.BCSHalting.MatrixBlockSubgroups
public import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic

/-! The actual top alphabet generates the elementary diagonal group, and
the actual H alphabet generates exactly the three-block matrices with
elementary middle diagonal. The equality is in the precise matrix
coordinates of the machine compiler. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixMachineSubgroups

open MatrixMachineWitness MatrixGroupGeneration MatrixBlockTransport
open MatrixBlockDecomposition MatrixBlockFactorEntries MatrixBlockSubgroups
open FiniteMatrixSpecialization

def elementary (J A : Type) [Fintype J] [DecidableEq J] [Ring A] :
    Subgroup (Matrix J J A)ˣ :=
  Subgroup.closure {u | ∃ (j l : J) (hjl : j ≠ l) (a : A), u = transvectionUnit j l hjl a}

theorem elementary_mem {J A : Type} [Fintype J] [DecidableEq J] [Ring A]
    {j l : J} (hjl : j ≠ l) (a : A) :
    transvectionUnit j l hjl a ∈ elementary J A :=
  Subgroup.subset_closure ⟨j, l, hjl, a, rfl⟩

def topEmbed (n : ℕ) : (Matrix (Fin (n + 3)) (Fin (n + 3)) A)ˣ →* G n :=
  (inMachine n).comp (leftDiag (Fin 4 ⊕ Unit))

theorem topEmbed_single (n : ℕ) {i j : Fin (n + 3)} (hij : i ≠ j) (a : A) :
    topEmbed n (transvectionUnit i j hij a) =
      transvectionUnit (top n i) (top n j) ((top n).injective.ne hij) a := by
  change inMachine n (leftDiag (Fin 4 ⊕ Unit) (transvectionUnit i j hij a)) = _
  rw [leftDiag_transvection]
  simp only [inMachine, unitsReindex_transvection, split_top]

theorem pGenerated_eq (n : ℕ) :
    pGenerated n = (elementary (Fin (n + 3)) A).map (topEmbed n) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨p, s⟩, rfl⟩
    refine ⟨transvectionUnit p.val.1 p.val.2 p.property
      (coeff (FreeAlgebra.ι (ZMod 2)) s), elementary_mem p.property _, ?_⟩
    rw [topEmbed_single]
    rfl
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hij, a, rfl⟩
    change topEmbed n (transvectionUnit i j hij a) ∈ pGenerated n
    rw [topEmbed_single]
    exact top_mem n hij a

def hSplit (n : ℕ) : Subgroup (HUnits (Fin (n + 3)) (Fin 4) Unit A) :=
  hSubgroup (Fin (n + 3)) Unit (elementary (Fin 4) A)

theorem mid_in_hSplit (n : ℕ) {j l : Fin 4} (hjl : j ≠ l) (a : A) :
    midSingle (Fin (n + 3)) Unit hjl a ∈ hSplit n := by
  apply (mem_hSubgroup _ _).mpr
  refine ⟨transvectionUnit j l hjl a, elementary_mem hjl a, 0, 0, 0, ?_⟩
  rw [midSingle_eq_diagonal]
  simp [hBlock, upperRight_zero]

theorem b_in_hSplit (n : ℕ) (i : Fin (n + 3)) (j : Fin 4) (a : A) :
    bSingle Unit i j a ∈ hSplit n := by
  apply (mem_hSubgroup _ _).mpr
  refine ⟨1, (elementary (Fin 4) A).one_mem, 0, Matrix.single i j a, 0, ?_⟩
  rw [← bFactor_single]
  simp [hBlock, upperRight_zero]

theorem v_in_hSplit (n : ℕ) (j : Fin 4) (a : A) :
    vSingle (Fin (n + 3)) j () a ∈ hSplit n := by
  apply (mem_hSubgroup _ _).mpr
  refine ⟨1, (elementary (Fin 4) A).one_mem, Matrix.single j () a, 0, 0, ?_⟩
  rw [← vFactor_single]
  simp [hBlock, upperRight_zero]

private theorem middle_diag_image (n : ℕ) (L : (Matrix (Fin 4) (Fin 4) A)ˣ)
    (hL : L ∈ elementary (Fin 4) A) :
    inMachine n (rightDiag (Fin (n + 3)) (leftDiag Unit L)) ∈ hGenerated n := by
  let f := (inMachine n).comp ((rightDiag (Fin (n + 3))).comp (leftDiag Unit))
  have hf : elementary (Fin 4) A ≤ (hGenerated n).comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, l, hjl, a, rfl⟩
    change inMachine n (rightDiag _ (leftDiag Unit (transvectionUnit j l hjl a))) ∈ hGenerated n
    rw [← midSingle_eq_diagonal, inMachine_mid]
    exact middle_mem n hjl a
  exact hf hL

theorem hGenerated_eq (n : ℕ) : hGenerated n = (hSplit n).map (inMachine n) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨s, rfl⟩
    rcases s with ⟨p, a⟩ | ⟨i, j⟩ | j
    · let x := coeff (FreeAlgebra.ι (ZMod 2)) a
      exact ⟨midSingle (Fin (n + 3)) Unit p.property x, mid_in_hSplit n p.property x,
        inMachine_mid n p.property x⟩
    · exact ⟨bSingle Unit i j 1, b_in_hSplit n i j 1, inMachine_b n i j 1⟩
    · exact ⟨vSingle (Fin (n + 3)) j () 1, v_in_hSplit n j 1, inMachine_v n j 1⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨L, hL, v, B, c, rfl⟩ := (mem_hSubgroup (elementary (Fin 4) A) g).1 hg
    rw [hBlock_factors, map_mul, map_mul, map_mul]
    have hv : inMachine n (vFactors v).prod ∈ hGenerated n := by
      rw [map_list_prod]
      apply (hGenerated n).list_prod_mem
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      unfold vFactors at hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      unfold entries at hp
      obtain ⟨⟨j, ⟨⟩⟩, _, rfl⟩ := List.mem_map.mp hp
      rw [vFactor_single, inMachine_v]
      exact v_mem n j _
    have hb : inMachine n (bFactors B).prod ∈ hGenerated n := by
      rw [map_list_prod]
      apply (hGenerated n).list_prod_mem
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      unfold bFactors at hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      unfold entries at hp
      obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp hp
      rw [bFactor_single, inMachine_b]
      exact b_mem n i j _
    have hc : inMachine n (cFactors c).prod ∈ hGenerated n := by
      rw [map_list_prod]
      apply (hGenerated n).list_prod_mem
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      unfold cFactors at hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      unfold entries at hp
      obtain ⟨⟨i, ⟨⟩⟩, _, rfl⟩ := List.mem_map.mp hp
      rw [cFactor_single, inMachine_c]
      exact c_mem n i _
    exact (hGenerated n).mul_mem
      ((hGenerated n).mul_mem ((hGenerated n).mul_mem hv (middle_diag_image n L hL)) hb) hc

end Papers.LowTotalDegree.BCSHalting.MatrixMachineSubgroups
