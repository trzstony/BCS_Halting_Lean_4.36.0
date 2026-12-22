module

public import Papers.LowTotalDegree.GridDecode
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! Linear restriction and coordinate interpolation for tensor-code robustness. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {F K D : Type} [Field K] [Fintype F] [Nonempty F] [DecidableEq D]

/-- The restriction homomorphism on a base code. -/
def codeRestrict (C : Submodule K (F → K)) (J : Set F) : C →ₗ[K] (J → K) where
  toFun c j := c.val j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Nonempty F] in
open scoped Classical in
/-- Agreement on more coordinates than permitted by the base code's
separation forces equality. -/
theorem codeRestrict_injective_of_card
    {C : Submodule K (F → K)} {J : Finset F} {d : ℕ}
    (hsep : ∀ f g : C, f ≠ g → (univ.filter (fun x => f.val x = g.val x)).card + d ≤ Fintype.card F)
    (hJ : Fintype.card F < J.card + d) :
    Function.Injective (codeRestrict C (J : Set F)) := by
  intro f g he
  by_contra hf
  have hsub : J ⊆ univ.filter (fun x => f.val x = g.val x) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, congrFun he ⟨a, ha⟩⟩
  have hc := Finset.card_le_card hsub
  have hs := hsep f g hf
  omega

/-- Local code membership of a table on a Cartesian box, expressed by
extension of each restricted axis to a base-code word. -/
def boxCode (C : Submodule K (F → K)) (R : D → Set F) (g : (D → F) → K) : Prop :=
  ∀ i (x : D → F), (∀ k, x k ∈ R k) →
    ∃ c : C, ∀ a ∈ R i, g (update x i a) = c.val a

omit [Fintype F] [Nonempty F] in
/-- When two box-code words agree on the smaller box, they also agree after
expanding one coordinate with injective base-code restriction. -/
theorem boxCode_unique_expand (C : Submodule K (F → K)) (R : D → Set F) (i : D)
    (f g : (D → F) → K) (hi : (R i).Nonempty)
    (hres : Function.Injective (codeRestrict C (R i)))
    (hf : boxCode C (update R i Set.univ) f) (hg : boxCode C (update R i Set.univ) g)
    (hagree : ∀ x, (∀ k, x k ∈ R k) → f x = g x) :
    ∀ x, (∀ k, x k ∈ update R i Set.univ k) → f x = g x := by
  intro x hx
  obtain ⟨a₀, ha₀⟩ := hi
  let v := update x i a₀
  have hR (a : F) (ha : a ∈ R i) (k : D) : update x i a k ∈ R k := by
    by_cases hk : k = i
    · subst k
      simpa only [update_self] using ha
    · simpa only [update_of_ne hk] using hx k
  have hv (k : D) : v k ∈ update R i Set.univ k := by
    by_cases hk : k = i
    · subst k
      simp
    · simpa only [v, update_of_ne hk] using hx k
  obtain ⟨cf, hcf⟩ := hf i v hv
  obtain ⟨cg, hcg⟩ := hg i v hv
  have hcgf : cg = cf := by
    apply hres
    funext a
    have ha : a.val ∈ update R i Set.univ i := by simp
    change cg.val a.val = cf.val a.val
    rw [← hcf a.val ha, ← hcg a.val ha,
      show update v i a.val = update x i a.val by simp [v, update_idem]]
    exact (hagree _ (hR _ a.property)).symm
  have ha : x i ∈ update R i Set.univ i := by simp
  have hsame : update v i (x i) = x := by simp [v, update_idem]
  rw [← hsame, hcf _ ha, hcg _ ha, hcgf]

end Papers.LowTotalDegree.Grid
