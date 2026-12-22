module

public import Papers.LowTotalDegree.EndToEnd
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! Uniform affine flats and their exact distinct-pair law. -/

@[expose] public section

namespace Papers.LowTotalDegree.AffineSpaces

open Finset EndToEnd Function Module

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {k m : ℕ}

local notation "V" j => (Fin j → F)

/-- The point set of an injective affine chart. -/
def flat (a : (V m)) (L : (V k) →ₗ[F] (V m)) : Finset (V m) :=
  univ.image fun x => a + L x

/-- All distinct affine k-flats in the ambient vector space. -/
noncomputable def flats (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k m : ℕ) : Finset (Finset (Fin m → F)) := by
  classical
  exact univ.filter fun S => ∃ a : Fin m → F, ∃ L : (Fin k → F) →ₗ[F] (Fin m → F),
    Injective L ∧ flat a L = S

lemma mem_flats {S : Finset (V m)} :
    S ∈ flats F k m ↔ ∃ a : (V m), ∃ L : (V k) →ₗ[F] (V m), Injective L ∧ flat a L = S := by
  classical
  simp [flats]

lemma mem_flat {a : (V m)} {L : (V k) →ₗ[F] (V m)} {x : (V m)} :
    x ∈ flat a L ↔ ∃ z : (V k), a + L z = x := by simp [flat]

lemma flat_inj {a : (V m)} {L : (V k) →ₗ[F] (V m)} (hL : Injective L) :
    Injective (fun z => a + L z) := fun _ _ h => hL (add_left_cancel h)

lemma card_flat {a : (V m)} {L : (V k) →ₗ[F] (V m)} (hL : Injective L) :
    (flat a L).card = Fintype.card F ^ k := by
  rw [flat, card_image_of_injective _ (flat_inj hL), card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Coordinate inclusion by extension by zero. -/
def initialEmbedding (_hkm : k ≤ m) : (V k) →ₗ[F] (V m) where
  toFun z i := if hi : (i : ℕ) < k then z ⟨i, hi⟩ else 0
  map_add' x y := by ext i; by_cases h : (i : ℕ) < k <;> simp [h]
  map_smul' c x := by ext i; simp

lemma initialEmbedding_injective (hkm : k ≤ m) : Injective (initialEmbedding (F := F) hkm) := by
  intro x y h
  funext i
  have he := congrFun h (Fin.castLE hkm i)
  simpa [initialEmbedding, i.isLt] using he

lemma flats_nonempty (hkm : k ≤ m) : (flats F k m).Nonempty :=
  ⟨flat 0 (initialEmbedding hkm), mem_flats.mpr
    ⟨0, initialEmbedding hkm, initialEmbedding_injective hkm, rfl⟩⟩

/-- Uniform weight on the distinct affine k-flats. -/
noncomputable def law (F : Type) [Field F] [Fintype F] [DecidableEq F] (k m : ℕ)
    (S : Finset (Fin m → F)) : ℝ :=
  if S ∈ flats F k m then 1 / (flats F k m).card else 0

lemma law_nonneg (S : Finset (V m)) : 0 ≤ law F k m S := by unfold law; split_ifs <;> positivity

lemma law_sum (hkm : k ≤ m) : ∑ S, law F k m S = 1 := by
  have hpos : 0 < ((flats F k m).card : ℝ) := by
    exact_mod_cast (flats_nonempty (F := F) hkm).card_pos
  simp only [law]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

/-- Two nonzero vectors can be matched by a linear automorphism, by extending each to a basis. -/
lemma exists_linearEquiv_of_ne_zero {u v : (V m)} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ E : (V m) ≃ₗ[F] (V m), E u = v := by
  classical
  let hU : LinearIndepOn F id ({u} : Set (V m)) := LinearIndepOn.singleton hu
  let hV : LinearIndepOn F id ({v} : Set (V m)) := LinearIndepOn.singleton hv
  let bu := Basis.extend hU
  let bv := Basis.extend hV
  let IU := hU.extend (Set.subset_univ _)
  let IV := hV.extend (Set.subset_univ _)
  let _ : Fintype IU := Fintype.ofFinite IU
  let _ : Fintype IV := Fintype.ofFinite IV
  let iu : IU := ⟨u, hU.subset_extend _ (by simp)⟩
  let iv : IV := ⟨v, hV.subset_extend _ (by simp)⟩
  let e : IU ≃ IV := Fintype.equivOfCardEq
    ((finrank_eq_card_basis bu).symm.trans (finrank_eq_card_basis bv))
  let e' := e.trans (Equiv.swap (e iu) iv)
  refine ⟨bu.equiv bv e', ?_⟩
  have he : e' iu = iv := by simp [e']
  have hbu : bu iu = u := Basis.extend_apply_self hU iu
  have hbv : bv iv = v := Basis.extend_apply_self hV iv
  calc (bu.equiv bv e') u = (bu.equiv bv e') (bu iu) := congrArg _ hbu.symm
    _ = bv iv := by rw [Basis.equiv_apply, he]
    _ = v := hbv

/-- An affine permutation with linear part E and translation c. -/
def perm (c : (V m)) (E : (V m) ≃ₗ[F] (V m)) : (V m) ≃ (V m) where
  toFun x := c + E x
  invFun y := E.symm (y - c)
  left_inv x := by simp [add_comm c]
  right_inv y := by simp [add_comm c]

/-- The affine automorphism group acts transitively on distinct ordered pairs. -/
lemma exists_perm_of_pair {a b c d : (V m)} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ r : (V m), ∃ E : (V m) ≃ₗ[F] (V m), perm r E a = c ∧ perm r E b = d := by
  obtain ⟨E, hE⟩ := exists_linearEquiv_of_ne_zero (sub_ne_zero.mpr hab.symm)
    (sub_ne_zero.mpr hcd.symm)
  refine ⟨c - E a, E, ?_, ?_⟩
  · change c - E a + E a = c
    abel
  · rw [map_sub] at hE
    change c - E a + E b = d
    rw [show c - E a + E b = c + (E b - E a) by abel, hE]
    abel

lemma map_flat (c a : (V m)) (E : (V m) ≃ₗ[F] (V m)) (L : (V k) →ₗ[F] (V m)) :
    (perm c E).finsetCongr (flat a L) = flat (c + E a) (E.toLinearMap.comp L) := by
  classical
  ext x
  simp only [Equiv.finsetCongr_apply, mem_map, Equiv.toEmbedding_apply, mem_flat]
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, by simp [perm, add_assoc]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, by simp [perm, add_assoc]⟩

lemma perm_symm (c : (V m)) (E : (V m) ≃ₗ[F] (V m)) :
    (perm c E).symm = perm (-E.symm c) E.symm := by
  apply Equiv.ext
  intro x
  change E.symm (x - c) = -E.symm c + E.symm x
  rw [map_sub]
  abel

lemma perm_flats (c : (V m)) (E : (V m) ≃ₗ[F] (V m)) (S : Finset (V m)) :
    (perm c E).finsetCongr S ∈ flats F k m ↔ S ∈ flats F k m := by
  have map (r : (V m)) (L : (V m) ≃ₗ[F] (V m)) {T : Finset (V m)} (hT : T ∈ flats F k m) :
      (perm r L).finsetCongr T ∈ flats F k m := by
    obtain ⟨a, B, hB, rfl⟩ := mem_flats.mp hT
    rw [map_flat]
    exact mem_flats.mpr ⟨_, _, L.injective.comp hB, rfl⟩
  refine ⟨fun h => ?_, map c E⟩
  have he := map (-E.symm c) E.symm h
  rwa [← perm_symm, ← Equiv.finsetCongr_symm, Equiv.symm_apply_apply] at he

lemma pairProb_perm (c a b : (V m)) (E : (V m) ≃ₗ[F] (V m)) :
    pairProb (law F k m) (perm c E a) (perm c E b) = pairProb (law F k m) a b := by
  simp only [pairProb_def]
  exact Fintype.sum_equiv (perm c E).finsetCongr.symm _ _ fun T => by
    let S := (perm c E).finsetCongr.symm T
    have hs : T = (perm c E).finsetCongr S := ((perm c E).finsetCongr.apply_symm_apply T).symm
    conv_lhs => rw [hs]
    simp only [law, perm_flats]
    simp only [Equiv.finsetCongr_apply, Finset.card_map, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    rfl

/-- Uniform affine flats satisfy the exact distinct-pair law. -/
theorem law_isPairLaw (hk : 1 ≤ k) (hkm : k ≤ m) : IsPairLaw (law F k m) := by
  classical
  have hq := two_le_card_F (F := F)
  have hn : 2 ≤ Fintype.card (V m) := (lineLaw_isPairLaw (F := F) (m := m) (by omega)).two_le_card
  have htwo (S : Finset (V m)) (hS : law F k m S ≠ 0) : 2 ≤ S.card := by
    have hs : S ∈ flats F k m := by by_contra h; simp [law, h] at hS
    obtain ⟨a, L, hL, rfl⟩ := mem_flats.mp hs
    rw [card_flat hL]
    calc 2 ≤ Fintype.card F := hq
      _ = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ k := Nat.pow_le_pow_right (by omega) hk
  refine ⟨hn, law_nonneg, law_sum hkm, htwo, fun a b hab => ?_⟩
  let w := pairProb (law F k m) a b
  have hw (x y : (V m)) (hxy : x ≠ y) : pairProb (law F k m) x y = w := by
    obtain ⟨c, E, ha, hb⟩ := exists_perm_of_pair hab hxy
    simpa only [ha, hb] using pairProb_perm (k := k) c a b E
  have htot := sum_pairProb (law F k m) htwo
  rw [law_sum hkm] at htot
  have hcount (x : (V m)) : (∑ y : (V m), if x ≠ y then (1 : ℝ) else 0) =
      (Fintype.card (V m) : ℝ) - 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [show (univ.filter fun y : (V m) => x ≠ y) = univ.erase x by ext; simp [eq_comm],
      card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega)]
    simp
  have hf (x y : (V m)) : (if x ≠ y then pairProb (law F k m) x y else 0) =
      w * (if x ≠ y then (1 : ℝ) else 0) := by
    split_ifs with h <;> simp [hw x y, h]
  simp only [hf, ← mul_sum, hcount, sum_const, card_univ, nsmul_eq_mul] at htot
  have hd : (0 : ℝ) < (Fintype.card (V m) : ℝ) * ((Fintype.card (V m) : ℝ) - 1) := by
    have : (2 : ℝ) ≤ Fintype.card (V m) := by exact_mod_cast hn
    exact mul_pos (by linarith) (by linarith)
  change w = _
  rw [eq_div_iff hd.ne']
  simpa only [mul_left_comm] using htot

end Papers.LowTotalDegree.AffineSpaces
