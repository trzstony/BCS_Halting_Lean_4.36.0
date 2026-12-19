module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovRankLift
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! The group-action part of Kassabov's rank lifts. A shear changes
the anchor slot by adding the active slot and fixes the other slots.
Consequently it transports the first-live layers into mutually
orthogonal subspaces of the anchor residual. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovRankShears

open EJKassabovPrefixLayers EJKassabovRankLift HilbertSubgroupProjection
open scoped InnerProductSpace

variable {G H A : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {n : ℕ} (U : G →* H ≃ₗᵢ[ℝ] H) (letter : Fin n → A → G)

def slot (i : Fin n) : Subgroup G := Subgroup.closure (Set.range (letter i))

def slotFixed (i : Fin n) : Submodule ℝ H := fixed U (slot letter i)

instance (i : Fin n) : (slotFixed U letter i).HasOrthogonalProjection :=
  inferInstanceAs ((fixed U (slot letter i)).HasOrthogonalProjection)

theorem closure_normalized_of_commute {S : Set G} {g : G}
    (h : ∀ t ∈ S, Commute g t) : g ∈ Subgroup.normalizer (Subgroup.closure S : Set G) := by
  apply Subgroup.normalizer_le_normalizer_closure
  rw [Subgroup.mem_set_normalizer_iff]
  intro t
  constructor
  · intro ht
    rw [(h t ht).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact ht
  · intro ht
    have he : g * t * g⁻¹ = t := by
      apply mul_left_cancel (a := g)
      calc
        _ = (g * t * g⁻¹) * g := (h _ ht).eq
        _ = _ := by group
    rwa [he] at ht

theorem slot_normalizes (hComm : ∀ i j a b, Commute (letter i a) (letter j b))
    (i j : Fin n) : slot letter i ≤ Subgroup.normalizer (slot letter j : Set G) := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨a, rfl⟩
  exact closure_normalized_of_commute (by rintro t ⟨b, rfl⟩; exact hComm i j a b)

theorem layer_in_active_residual (hComm : ∀ i j a b, Commute (letter i a) (letter j b))
    (k : Fin n) (v : H) (hv : v ∈ layer (slotFixed U letter) k.val) :
    v ∈ (slotFixed U letter k)ᗮ := by
  let P := slot letter k
  let z := expectation U P v
  have hz : z ∈ fixed U P := (fixed U P).starProjection_apply_mem v
  have hZ : z ∈ slotPrefix (slotFixed U letter) (k.val + 1) := by
    rw [prefix_mem]
    intro j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
    · have hvj := (prefix_mem _ _ _).1 hv.1 j h
      intro g hg
      change U g (expectation U P v) = _
      rw [expectation_normalizer U P g (slot_normalizes letter hComm j k hg), hvj g hg]
    · have h' : j = k := Fin.ext h
      subst j
      exact hz
  have hInner := (Submodule.mem_orthogonal _ _).1 hv.2 z hZ
  change ⟪z, v⟫_ℝ = 0 at hInner
  have he := Submodule.starProjection_inner_eq_zero v z hz
  change ⟪v - z, z⟫_ℝ = 0 at he
  rw [inner_sub_left, real_inner_comm z v, hInner, zero_sub, neg_eq_zero, inner_self_eq_zero] at he
  change v ∈ (fixed U P)ᗮ
  rw [← (fixed U P).ker_starProjection, LinearMap.mem_ker]
  exact he

theorem shear_transports_rank
    (hComm : ∀ i j a b, Commute (letter i a) (letter j b))
    (r m : ℕ) (hr : 0 < r) (hrm : r + m ≤ n) (h0 : 0 < n)
    (s : Fin m → G)
    (hAnchor : ∀ (i : Fin m) (a : A),
      s i * letter ⟨0, h0⟩ a * (s i)⁻¹ =
        letter ⟨0, h0⟩ a * letter ⟨r + i.val, by omega⟩ a)
    (hAway : ∀ i j a, j.val ≠ 0 → Commute (s i) (letter j a))
    (v : H) (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hBase : ‖(slotPrefix (slotFixed U letter) r)ᗮ.starProjection v‖ ≤ a)
    (hAnchorBase : ‖(slotFixed U letter ⟨0, h0⟩)ᗮ.starProjection v‖ ≤ a)
    (hMove : ∀ i, ‖U (s i) v - v‖ ≤ δ) :
    ‖(slotPrefix (slotFixed U letter) (r + m))ᗮ.starProjection v‖ ≤
      Real.sqrt 2 * a + Real.sqrt m * δ := by
  let i0 : Fin n := ⟨0, h0⟩
  let idx (i : Fin m) : Fin n := ⟨r + i.val, by omega⟩
  have hNorm (i : Fin m) (j : Fin n) (hj : j.val ≠ 0) :
      s i ∈ Subgroup.normalizer (slot letter j : Set G) :=
    closure_normalized_of_commute (by rintro g ⟨a, rfl⟩; exact hAway i j a hj)
  have hAt (i : Fin m) :
      (layer (slotFixed U letter) (r + i.val)).map (U (s i)).toLinearEquiv.toLinearMap ≤
        (slotFixed U letter (idx i))ᗮ := by
    rintro w ⟨z, hz, rfl⟩
    exact orthogonal_preserved_by_normalizer U _ _
      (hNorm i (idx i) (by dsimp [idx]; omega))
      (layer_in_active_residual U letter hComm (idx i) z hz)
  have hFirst (i : Fin m) :
      (layer (slotFixed U letter) (r + i.val)).map (U (s i)).toLinearEquiv.toLinearMap ≤
        (slotFixed U letter i0)ᗮ := by
    rintro w ⟨z, hz, rfl⟩
    let P := slot letter i0
    let Q := slot letter (idx i)
    let b := U (s i) z
    have hz0 : z ∈ slotFixed U letter i0 := (prefix_mem _ _ _).1 hz.1 _ (by dsimp [i0]; omega)
    have hbQ : b ∈ (fixed U Q)ᗮ := hAt i ⟨z, hz, rfl⟩
    have hPair (x : A) : U (letter i0 x * letter (idx i) x) b = b := by
      change U (letter i0 x * letter (idx i) x) (U (s i) z) = U (s i) z
      rw [← hAnchor i x, act_conj, hz0 _ (Subgroup.subset_closure ⟨x, rfl⟩)]
    let D := Subgroup.closure (Set.range fun x : A => letter i0 x * letter (idx i) x)
    have hbD : b ∈ fixed U D := (fixed_closure U _ b).2 (by rintro _ ⟨x, rfl⟩; exact hPair x)
    have hNormD : D ≤ Subgroup.normalizer (P : Set G) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, rfl⟩
      exact ((Subgroup.normalizer (P : Set G)).mul_mem
        (slot_normalizes letter hComm i0 i0 (Subgroup.subset_closure ⟨x, rfl⟩))
        (slot_normalizes letter hComm (idx i) i0 (Subgroup.subset_closure ⟨x, rfl⟩)))
    let c := expectation U P b
    have hcP : c ∈ fixed U P := (fixed U P).starProjection_apply_mem b
    have hcD : c ∈ fixed U D := by
      intro g hg
      change U g (expectation U P b) = _
      rw [expectation_normalizer U P g (hNormD hg), hbD g hg]
    have hcQ : c ∈ fixed U Q := by
      apply (fixed_closure U _ c).2
      rintro _ ⟨x, rfl⟩
      have hp := hcP (letter i0 x) (Subgroup.subset_closure ⟨x, rfl⟩)
      have hd := hcD _ (Subgroup.subset_closure ⟨x, rfl⟩)
      rw [act_mul] at hd
      exact (U (letter i0 x)).injective (hd.trans hp.symm)
    have hc0 : ⟪c, b⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hbQ c hcQ
    have he := Submodule.starProjection_inner_eq_zero b c hcP
    change ⟪b - c, c⟫_ℝ = 0 at he
    rw [inner_sub_left, real_inner_comm c b, hc0, zero_sub, neg_eq_zero, inner_self_eq_zero] at he
    change b ∈ (fixed U P)ᗮ
    rw [← (fixed U P).ker_starProjection, LinearMap.mem_ker]
    exact he
  have hBefore (i j : Fin m) (hij : i < j) :
      (layer (slotFixed U letter) (r + j.val)).map (U (s j)).toLinearEquiv.toLinearMap ≤
        slotFixed U letter (idx i) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzi := (prefix_mem _ _ _).1 hz.1 (idx i) (by dsimp [idx]; omega)
    apply (fixed_closure U _ _).2
    rintro _ ⟨b, rfl⟩
    have he := (hAway j (idx i) b (by dsimp [idx]; omega)).eq
    change U (letter (idx i) b) (U (s j) z) = U (s j) z
    rw [← act_mul, ← he, act_mul, hzi _ (Subgroup.subset_closure ⟨b, rfl⟩)]
  exact rank_lift (slotFixed U letter) r m hrm h0 (fun i => U (s i)) hFirst hAt hBefore
    v a δ ha hδ hBase hAnchorBase hMove

end Papers.LowTotalDegree.BCSHalting.EJKassabovRankShears
