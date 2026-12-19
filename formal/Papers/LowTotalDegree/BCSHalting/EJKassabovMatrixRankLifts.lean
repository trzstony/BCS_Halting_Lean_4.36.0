module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovFullSlotShears
public import Papers.LowTotalDegree.BCSHalting.EJKassabovRankShears
public import Papers.LowTotalDegree.BCSHalting.EJKassabovCutoffLimit
import Mathlib.Tactic

/-! Concrete rank growth on a rectangular translation subgroup.
First lift two coordinates in a distinguished column to its
whole column; then lift that column to the entire rectangle.
Both lifts use the same verified first-live-slot argument. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovMatrixRankLifts

open EJKassabovRankShears EJKassabovPrefixLayers EJKassabovRectangularAction
open EJKassabovFullSlotShears CorrectedCodeMatrixAction HilbertSubgroupProjection
open EJKassabovScalars EJKazhdanScalars
open scoped BigOperators

variable {I J A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Ring A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def rowInColumnLetter (j : J) (i : I) (a : A) : elementary (I ⊕ J) A :=
  upper (Matrix.single i j a)

def wholeColLetter (j : J) (w : I → A) : elementary (I ⊕ J) A := upper (wholeColumn j w)

def columnInRowLetter (i : I) (j : J) (a : A) : elementary (I ⊕ J) A :=
  upper (Matrix.single i j a)

def wholeRowLetter (i : I) (w : J → A) : elementary (I ⊕ J) A := upper (wholeRow i w)

omit [CompleteSpace H] in
theorem upper_sum_fixed {K : Type} (U : elementary (I ⊕ J) A →* H ≃ₗᵢ[ℝ] H)
    (v : H) (s : Finset K) (B : K → Matrix I J A)
    (h : ∀ k ∈ s, U (upper (B k)) v = v) :
    U (upper (∑ k ∈ s, B k)) v = v := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, upper_zero, map_one]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, upper_add, act_mul,
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk)),
      h i (Finset.mem_insert_self i s)]

variable {p q : ℕ}

omit [CompleteSpace H] in
theorem constituent_column_fixed (U : elementary (Fin p ⊕ Fin q) A →* H ≃ₗᵢ[ℝ] H)
    (v : H) (j : Fin q) :
    v ∈ slotFixed U (wholeColLetter (I := Fin p) (A := A)) j ↔
      ∀ i : Fin p, v ∈ slotFixed U (rowInColumnLetter j) i := by
  constructor
  · intro h i
    apply (fixed_closure U _ v).2
    rintro _ ⟨a, rfl⟩
    let b : Fin p → A := fun k => if i = k then a else 0
    have hB : Matrix.single i j a = wholeColumn j b := by
      ext k l
      by_cases hi : i = k <;> by_cases hj : j = l <;> simp [Matrix.single, wholeColumn, b, hi, hj]
    have hw := (fixed_closure U _ v).1 h _ ⟨b, rfl⟩
    change U (upper (Matrix.single i j a)) v = _
    rwa [hB]
  · intro h
    apply (fixed_closure U _ v).2
    rintro _ ⟨w, rfl⟩
    change U (upper (wholeColumn j w)) v = v
    rw [wholeColumn_add_entries]
    exact upper_sum_fixed U v _ _ (fun i _ => (fixed_closure U _ v).1 (h i) _ ⟨w i, rfl⟩)

omit [CompleteSpace H] in
theorem all_col_fixed (U : elementary (Fin p ⊕ Fin q) A →* H ≃ₗᵢ[ℝ] H)
    (v : H) :
    v ∈ fixed U (upperMap (I := Fin p) (J := Fin q) (A := A)).range ↔
      ∀ j : Fin q, v ∈ slotFixed U (wholeColLetter (I := Fin p) (A := A)) j := by
  constructor
  · intro h j
    apply (fixed_closure U _ v).2
    rintro _ ⟨w, rfl⟩
    exact h _ ⟨Multiplicative.ofAdd (wholeColumn j w), rfl⟩
  · intro h g hg
    obtain ⟨B, rfl⟩ := hg
    have he : B.toAdd = ∑ j : Fin q, wholeColumn j (fun i => B.toAdd i j) := by
      ext i j
      rw [Matrix.sum_apply, Finset.sum_eq_single j]
      · simp [wholeColumn]
      · intro k _ hk
        simp [wholeColumn, hk]
      · exact fun h => (h (Finset.mem_univ j)).elim
    change U (upper B.toAdd) v = v
    rw [he]
    exact upper_sum_fixed U v _ _ (fun j _ =>
      (fixed_closure U _ v).1 (h j) _ ⟨fun i => B.toAdd i j, rfl⟩)

omit [CompleteSpace H] in
private theorem commute_of_conj_eq {G : Type*} [Group G] {s t : G}
    (h : s * t * s⁻¹ = t) : Commute s t := by
  change s * t = t * s
  apply mul_right_cancel (b := s⁻¹)
  rw [h, mul_assoc, mul_inv_cancel, mul_one]

omit [CompleteSpace H] in
theorem residual_norm_mono {P Q : Submodule ℝ H} [P.HasOrthogonalProjection]
    [Q.HasOrthogonalProjection] (h : P ≤ Q) (v : H) :
    ‖Qᗮ.starProjection v‖ ≤ ‖Pᗮ.starProjection v‖ := by
  have he := congrArg (fun T : H →L[ℝ] H => T v)
    (Submodule.starProjection_comp_starProjection_of_le (Submodule.orthogonal_le h))
  change Qᗮ.starProjection (Pᗮ.starProjection v) = Qᗮ.starProjection v at he
  rw [← he]
  exact Qᗮ.norm_starProjection_apply_le _

omit [CompleteSpace H] in
private theorem proj_eq_of_eq {P Q : Submodule ℝ H} [P.HasOrthogonalProjection]
    [Q.HasOrthogonalProjection] (h : P = Q) (v : H) :
    P.starProjection v = Q.starProjection v := by
  subst Q
  rfl

theorem rows_to_whole_column (hp : 2 ≤ p) (j : Fin q)
    (U : elementary (Fin p ⊕ Fin q) A →* H ≃ₗᵢ[ℝ] H)
    (v : H) (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hBase : ‖(slotPrefix (slotFixed U (rowInColumnLetter j)) 2)ᗮ.starProjection v‖ ≤ a)
    (hRoot : ∀ i k : Fin p, ∀ hik : i ≠ k, ‖U (rowRoot i k hik) v - v‖ ≤ δ) :
    ‖(slotFixed U wholeColLetter j)ᗮ.starProjection v‖ ≤
      Real.sqrt 2 * a + Real.sqrt p * δ := by
  let L := rowInColumnLetter (I := Fin p) (A := A) j
  let i0 : Fin p := ⟨0, by omega⟩
  let idx (i : Fin (p - 2)) : Fin p := ⟨2 + i.val, by omega⟩
  have hid (i : Fin (p - 2)) : idx i ≠ i0 := fun e => by
    have hh := congrArg Fin.val e
    dsimp [idx, i0] at hh
    omega
  let T (i : Fin (p - 2)) := rowRoot (J := Fin q) (A := A) (idx i) i0 (hid i)
  have hComm : ∀ (i k : Fin p) (a b : A), Commute (L i a) (L k b) :=
    fun _ _ _ _ => upper_commute _ _
  have hAnchor (i : Fin (p - 2)) (b : A) :
      T i * L i0 b * (T i)⁻¹ = L i0 b * L (idx i) b := by
    have h := row_shear_single_at (idx i) i0 (hid i) j (1 : A) b
    rwa [one_mul] at h
  have hAway (i : Fin (p - 2)) (k : Fin p) (b : A) (hk : k.val ≠ 0) :
      Commute (T i) (L k b) :=
    commute_of_conj_eq (row_shear_single_away _ _ _ (hid i)
      (fun he => hk (congrArg Fin.val he.symm)) j 1 b)
  have h0 : (slotPrefix (slotFixed U L) 2) ≤ slotFixed U L i0 := by
    intro w hw
    exact (prefix_mem _ _ _).1 hw i0 (by change 0 < 2; decide)
  have hAnchorBase := (residual_norm_mono h0 v).trans hBase
  have hr := shear_transports_rank U L hComm 2 (p - 2) (by norm_num) (by omega)
    (by omega) T hAnchor hAway v a δ ha hδ hBase hAnchorBase (fun i => hRoot _ _ (hid i))
  have hp' : 2 + (p - 2) = p := by omega
  rw [hp'] at hr
  have he : slotPrefix (slotFixed U L) p = slotFixed U wholeColLetter j := by
    ext x
    rw [constituent_column_fixed, prefix_mem]
    exact ⟨fun h k => h k k.isLt, fun h k _ => h k⟩
  rw [proj_eq_of_eq (congrArg (fun S : Submodule ℝ H => Sᗮ) he) v] at hr
  exact hr.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 2)) hδ))

theorem columns_to_rectangle_from [CharP A 2] (r : ℕ) (hr0 : 0 < r) (hrq : r ≤ q)
    (U : elementary (Fin p ⊕ Fin q) A →* H ≃ₗᵢ[ℝ] H)
    (v : H) (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hBase : ‖(slotPrefix (slotFixed U wholeColLetter) r)ᗮ.starProjection v‖ ≤ a)
    (hRoot : ∀ i j : Fin q, ∀ hij : i ≠ j, ‖U (colRoot i j hij) v - v‖ ≤ δ) :
    ‖(fixed U (upperMap (I := Fin p) (J := Fin q) (A := A)).range)ᗮ.starProjection v‖ ≤
      Real.sqrt 2 * a + Real.sqrt q * δ := by
  let L := wholeColLetter (I := Fin p) (J := Fin q) (A := A)
  let j0 : Fin q := ⟨0, by omega⟩
  let idx (i : Fin (q - r)) : Fin q := ⟨r + i.val, by omega⟩
  have hid (i : Fin (q - r)) : j0 ≠ idx i := fun e => by
    have hh := congrArg Fin.val e
    dsimp [idx, j0] at hh
    omega
  let T (i : Fin (q - r)) := colRoot (I := Fin p) (A := A) j0 (idx i) (hid i)
  have hComm : ∀ (i k : Fin q) (a b : Fin p → A), Commute (L i a) (L k b) :=
    fun _ _ _ _ => upper_commute _ _
  have hAnchor (i : Fin (q - r)) (b : Fin p → A) :
      T i * L j0 b * (T i)⁻¹ = L j0 b * L (idx i) b := by
    have h := col_shear_wholeCol j0 (idx i) j0 (hid i) b
    rwa [ite_eq_left rfl] at h
  have hAway (i : Fin (q - r)) (k : Fin q) (b : Fin p → A) (hk : k.val ≠ 0) :
      Commute (T i) (L k b) := by
    apply commute_of_conj_eq
    have h := col_shear_wholeCol j0 (idx i) k (hid i) b
    have hk' : k ≠ j0 := fun he => hk (congrArg Fin.val he)
    rw [ite_eq_right hk', upper_zero, mul_one] at h
    exact h
  have h0 : slotPrefix (slotFixed U L) r ≤ slotFixed U L j0 := by
    intro w hw
    exact (prefix_mem _ _ _).1 hw j0 hr0
  have hAnchorBase := (residual_norm_mono h0 v).trans hBase
  have hr := shear_transports_rank U L hComm r (q - r) hr0 (by omega)
    (by omega) T hAnchor hAway v a δ ha hδ hBase hAnchorBase (fun i => hRoot _ _ (hid i))
  have hq' : r + (q - r) = q := by omega
  rw [hq'] at hr
  have he : slotPrefix (slotFixed U L) q = fixed U (upperMap (I := Fin p) (J := Fin q)).range := by
    ext x
    rw [all_col_fixed, prefix_mem]
    exact ⟨fun h k => h k k.isLt, fun h k _ => h k⟩
  rw [proj_eq_of_eq (congrArg (fun S : Submodule ℝ H => Sᗮ) he) v] at hr
  exact hr.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le q r)) hδ))

theorem columns_to_rectangle [CharP A 2] (hq : 1 ≤ q)
    (U : elementary (Fin p ⊕ Fin q) A →* H ≃ₗᵢ[ℝ] H)
    (v : H) (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hBase : ‖(slotFixed U wholeColLetter ⟨0, by omega⟩)ᗮ.starProjection v‖ ≤ a)
    (hRoot : ∀ i j : Fin q, ∀ hij : i ≠ j, ‖U (colRoot i j hij) v - v‖ ≤ δ) :
    ‖(fixed U (upperMap (I := Fin p) (J := Fin q) (A := A)).range)ᗮ.starProjection v‖ ≤
      Real.sqrt 2 * a + Real.sqrt q * δ := by
  apply columns_to_rectangle_from 1 (by norm_num) hq U v a δ ha hδ _ hRoot
  have h0 : slotPrefix (slotFixed U wholeColLetter) 1 =
      slotFixed U wholeColLetter ⟨0, by omega⟩ := by
    ext w
    rw [prefix_mem]
    exact ⟨fun h => h _ (by change 0 < 1; decide), fun h j hj => by
      have h' : j = ⟨0, by omega⟩ := Fin.ext (by change j.val = 0; omega)
      rwa [h']⟩
  rw [proj_eq_of_eq (congrArg (fun S : Submodule ℝ H => Sᗮ) h0) v]
  exact hBase

/-- After the two-coordinate bound, the genuine rectangular
representation satisfies the exact coefficient in EJ Proposition
6.1. The horizontal base is used only when there is just one row. -/
theorem rectangular_move_of_two_slots [CharP A 2]
    (hp : 0 < p) (hq : 0 < q) (hpq : 3 ≤ p + q)
    (U : elementary (Fin p ⊕ Fin q) A →* H ≃ₗᵢ[ℝ] H)
    (v : H) (δ : ℝ) (hδ : 0 ≤ δ)
    (hBaseRow : 2 ≤ p →
      ‖(slotPrefix (slotFixed U (rowInColumnLetter (⟨0, hq⟩ : Fin q))) 2)ᗮ.starProjection v‖
        ≤ 16 * δ)
    (hBaseCol : p = 1 → 2 ≤ q → ‖(slotPrefix (slotFixed U wholeColLetter) 2)ᗮ.starProjection v‖
        ≤ 16 * δ)
    (hRows : ∀ i k : Fin p, ∀ hik : i ≠ k, ‖U (rowRoot i k hik) v - v‖ ≤ δ)
    (hCols : ∀ i j : Fin q, ∀ hij : i ≠ j, ‖U (colRoot i j hij) v - v‖ ≤ δ)
    (B : Matrix (Fin p) (Fin q) A) :
    ‖U (upper B) v - v‖ ≤ relativeFactor (p + q) * δ := by
  let P := fixed U (upperMap (I := Fin p) (J := Fin q) (A := A)).range
  let s := ‖Pᗮ.starProjection v‖
  have hMove : ‖U (upper B) v - v‖ ≤ 2 * s := by
    let w := Pᗮ.starProjection v
    have hp' : P.starProjection v ∈ P := P.starProjection_apply_mem v
    have hFix : U (upper B) (P.starProjection v) = P.starProjection v :=
      hp' _ ⟨Multiplicative.ofAdd B, rfl⟩
    have hEq : U (upper B) w - w = U (upper B) v - v := by
      change U (upper B) (Pᗮ.starProjection v) - Pᗮ.starProjection v = _
      rw [Submodule.starProjection_orthogonal_val, map_sub, hFix, sub_sub_sub_cancel_right]
    rw [← hEq]
    calc
      _ ≤ ‖U (upper B) w‖ + ‖w‖ := norm_sub_le _ _
      _ = _ := by rw [LinearIsometryEquiv.norm_map, two_mul]
  by_cases hP : 2 ≤ p
  · let r := ‖(slotFixed U wholeColLetter (⟨0, hq⟩ : Fin q))ᗮ.starProjection v‖
    have hR := rows_to_whole_column hP ⟨0, hq⟩ U v (16 * δ) δ
      (by positivity) hδ (hBaseRow hP) hRows
    have hS := columns_to_rectangle (show 1 ≤ q by omega) U v r δ
      (norm_nonneg _) hδ (le_refl _) hCols
    exact rectangular_budget p q (p + q) le_rfl (16 * δ) r s _ δ hδ le_rfl hR hS hMove
  · have hp' : p = 1 := by omega
    have hq' : 2 ≤ q := by omega
    have hS := columns_to_rectangle_from 2 (by norm_num) hq' U v
      (16 * δ) δ (by positivity) hδ (hBaseCol hp' hq') hCols
    have hR : 16 * δ ≤ Real.sqrt 2 * (16 * δ) + Real.sqrt p * δ := by
      have hr := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ 2 by norm_num)
      have hm := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 16 * δ)
      have hh : 16 * δ ≤ Real.sqrt 2 * (16 * δ) := by simpa only [one_mul] using hm
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    exact rectangular_budget p q (p + q) le_rfl (16 * δ) (16 * δ) s _ δ hδ
      le_rfl hR hS hMove

end Papers.LowTotalDegree.BCSHalting.EJKassabovMatrixRankLifts
