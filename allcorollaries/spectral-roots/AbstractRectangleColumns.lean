import AbstractRectanglePacking
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-! The second rectangle collection, this time by columns. An element
of a single column lies in the subgroup of all roots of that column. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open AbstractEJRootBlocks RootSystem Finset
open scoped BigOperators

variable {I A G K : Type} [Fintype I] [Group G] [Ring A] [RootSystem I A G]
variable (color : I → K) {b c : K} (hbc : b ≠ c)

def packHom : Multiplicative (Positions color b c → A) →* G where
  toFun a := pack color hbc a.toAdd
  map_one' := pack_zero (A := A) color hbc
  map_mul' a d := pack_add color hbc a.toAdd d.toAdd

def allColumn (j : I) : Subgroup G :=
  Subgroup.closure {g : G | ∃ (i : I) (hij : i ≠ j) (a : A), g = root i j hij a}

open Classical in
def maskColumn (a : Positions color b c → A) (j : I) (p : Positions color b c) : A :=
  if p.2.val = j then a p else 0

theorem sum_maskColumn (a : Positions color b c → A) :
    (∑ j : I, maskColumn color a j) = a := by
  classical
  ext p
  simp [maskColumn]

theorem pack_mask_mem (a : Positions color b c → A) (j : I) :
    pack color hbc (maskColumn color a j) ∈ allColumn (A := A) (G := G) j := by
  classical
  unfold pack
  apply Subgroup.noncommProd_mem
  intro p _
  by_cases h : p.2.val = j
  · subst j
    apply Subgroup.subset_closure
    exact ⟨p.1.val, _, maskColumn color a p.2.val p, rfl⟩
  · simp only [maskColumn, h, ite_false, entry]
    rw [root_zero]
    exact Subgroup.one_mem _

variable [CharP A 2]

open Classical in
/-- Every member of the rectangle is a product indexed over all columns
(outside columns contribute the identity), with commuting involutions. -/
theorem block_as_columns (hbc : b ≠ c) (g : G) (hg : g ∈ block (A := A) color b c) :
    ∃ (col : I → G) (hc : ((univ : Finset I) : Set I).Pairwise (fun i j => Commute (col i) (col j))),
      (∀ i, col i * col i = 1) ∧
      g = univ.noncommProd col hc ∧ ∀ i, col i ∈ allColumn (A := A) (G := G) i := by
  classical
  obtain ⟨a,rfl⟩ := block_exists_pack color hbc g hg
  let a' : I → Multiplicative (Positions color b c → A) :=
    fun i => Multiplicative.ofAdd (maskColumn color a i)
  let col := fun i => packHom color hbc (a' i)
  have hc : ((univ : Finset I) : Set I).Pairwise (fun i j => Commute (col i) (col j)) :=
    fun i _ j _ _ => (Commute.all (a' i) (a' j)).map (packHom color hbc)
  refine ⟨col,hc,?_,?_,fun i => pack_mask_mem color hbc a i⟩
  · intro i
    change pack color hbc (maskColumn color a i) * pack color hbc (maskColumn color a i) = 1
    rw [← pack_add]
    have h : maskColumn color a i + maskColumn color a i = 0 := by
      funext p
      exact CharTwo.add_self_eq_zero _
    rw [h, pack_zero]
  · calc
      pack color hbc a = packHom color hbc (Multiplicative.ofAdd a) := rfl
      _ = packHom color hbc (∏ i : I, a' i) := by
        change _ = packHom color hbc (∏ i : I, Multiplicative.ofAdd (maskColumn color a i))
        congr 1
        change a = (∏ i : I, Multiplicative.ofAdd (maskColumn color a i)).toAdd
        rw [toAdd_prod]
        exact (sum_maskColumn color a).symm
      _ = univ.noncommProd col hc := by
        rw [← Finset.noncommProd_eq_prod univ a']
        exact map_noncommProd univ a' _ (packHom color hbc)

end HaltingLCS.SpectralRoots
