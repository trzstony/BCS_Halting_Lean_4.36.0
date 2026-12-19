module

public import Papers.LowTotalDegree.Stability
public import Papers.LowTotalDegree.Spectral
import Mathlib.Tactic

/-!
# The square case of the two-copy comparison

This is the "useful special case" in section 2 of `revised/label-free-final.tex`.
The subunital self-adjoint CP map is completed by a single positive Kraus operator.
-/

@[expose] public section

namespace Papers.LowTotalDegree.ChoiMap

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "CM" => Matrix (n × n) (n × n) ℂ

/-- The Choi matrix of a single Kraus operator. -/
def atomChoi (K : Matrix n n ℂ) : CM :=
  vecMulVec (hvec K) (star (hvec K))

omit [Fintype n] [DecidableEq n] in
lemma atomChoi_isSA {K : Matrix n n ℂ} (hK : K.IsHermitian) : IsSA (atomChoi K) := by
  unfold IsSA
  ext i j
  have h (a b : n) : star (K b a) = K a b := congrFun (congrFun hK a) b
  simp only [atomChoi, conjSwap_apply, vecMulVec_apply, hvec, Pi.star_apply, star_mul',
    Prod.fst_swap, Prod.snd_swap, h]

omit [Fintype n] [DecidableEq n] in
lemma atomChoi_psd (K : Matrix n n ℂ) : (atomChoi K).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- A rank-one CP correction completes both marginals of a self-adjoint subunital CP map. -/
theorem exists_completion {C : CM} (hC : Adm C) :
    ∃ E : CM, E.PosSemidef ∧ IsSA E ∧ ofChoi (C + E) 1 = 1 := by
  let K := Joint.Spec.sqrtM hC.isHermitian
  refine ⟨atomChoi K, atomChoi_psd K, atomChoi_isSA (Joint.Spec.sqrtM_herm _), ?_⟩
  rw [ofChoi_add, LinearMap.add_apply, atomChoi, ofChoi_vec, mul_one,
    (Joint.Spec.sqrtM_herm _).eq, Joint.Spec.sqrtM_mul_self _ hC]
  abel

/-- Complete the map `S` to a bistochastic map, then its square dominates `S²` in CP order. -/
theorem exists_bistochastic_square {S : CM} (hS : S.PosSemidef) (hSA : IsSA S) (hS1 : Adm S) :
    ∃ V : CM, V.PosSemidef ∧ IsSA V ∧ ofChoi V 1 = 1 ∧ (comp V V - comp S S).PosSemidef := by
  obtain ⟨E, hE, hEA, hV⟩ := exists_completion hS1
  refine ⟨S + E, hS.add hE, hSA.add hEA, hV, ?_⟩
  have h : comp (S + E) (S + E) - comp S S = comp S E + comp E S + comp E E := by
    simp only [comp_add_left, comp_add_right]
    abel
  rw [h]
  exact ((comp_posSemidef hS hE).add (comp_posSemidef hE hS)).add (comp_posSemidef hE hE)

/-- Stability specialized to the paper's square case, with no additional bistochastic witness
required from the caller. -/
theorem stability_square [Nonempty n] {S : CM} (hS : S.PosSemidef) (hSA : IsSA S) (hS1 : Adm S)
    (L : CM →ₗ[ℝ] CM) (hL : ∀ C : CM, C.PosSemidef → (L C).PosSemidef)
    (hLsa : ∀ C : CM, C.PosSemidef → IsSA C → IsSA (L C))
    (hMarg : ∀ C : CM, C.PosSemidef → (ofChoi (comp S S) (ofChoi C 1) - ofChoi (L C) 1).PosSemidef)
    {K : Set CM} (hne : K.Nonempty) (hconv : Convex ℝ K) (hK : KHyp K)
    (hRestore : ∀ Φ ∈ K, 11 / 12 ≤ mass (L (comp (comp Φ (comp S S)) Φ)) ∧
      ∃ V ∈ closure K, (V - L (comp (comp Φ (comp S S)) Φ)).PosSemidef) :
    ∃ Γ : CM, Γ.PosSemidef ∧ IsSA Γ ∧ Adm Γ ∧ Γ ≠ 0 ∧ Nc Γ / 2 ≤ Nc (L Γ) := by
  obtain ⟨V, hV, hVsa, hVone, hVS⟩ := exists_bistochastic_square hS hSA hS1
  have hdom (X : Matrix n n ℂ) (hX : X.PosSemidef) :
      (ofChoi V (ofChoi V X) - ofChoi (comp S S) X).PosSemidef := by
    have hp := isPositiveMap_ofChoi hVS X hX
    simpa only [ofChoi_sub, LinearMap.sub_apply, ofChoi_comp, LinearMap.comp_apply] using hp
  let D : CompData n :=
    { T := comp S S
      T_psd := comp_posSemidef hS hS
      L := L
      L_pos := hL
      V0 := ofChoi V
      V0adj := ofChoi V
      V0_pos := isPositiveMap_ofChoi hV
      V0_adj := isHSSelfAdjoint_of_isSA hVsa
      V0_one := hVone
      V0adj_one := hVone
      hT := hdom
      hL := fun C hC => by
        have h := (hdom (ofChoi C 1) (isPositiveMap_ofChoi hC 1 PosSemidef.one)).add (hMarg C hC)
        rw [sub_add_sub_cancel] at h
        exact h }
  exact stability D (hSA.comp hSA) hLsa hne hconv hK hRestore

end Papers.LowTotalDegree.ChoiMap
