import Papers.LowTotalDegree.BCSHalting.TraceCharacter
import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic

/-! A finite spectral law on the actual binary dual. The Hilbert space
need not be finite dimensional or complete. -/

noncomputable section

namespace HaltingLCS.SpectralRoots.FiniteColumnSpectrum

open Papers.LowTotalDegree.BCSHalting.TraceCharacter
open Finset
open scoped BigOperators InnerProductSpace

abbrev Dual (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  V →ₗ[ZMod 2] ZMod 2

variable {V W H : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real binary character attached to a functional. -/
def char (l : Dual V) (a : V) : ℝ := bitSign (l a)

theorem char_add (l : Dual V) (a b : V) :
    char l (a + b) = char l a * char l b := by
  rw [char, map_add, bitSign_add]
  rfl

theorem add_char (l k : Dual V) (a : V) :
    char (l + k) a = char l a * char k a := by
  simp only [char, LinearMap.add_apply, bitSign_add]

theorem char_cases (l : Dual V) (a : V) : char l a = 1 ∨ char l a = -1 := by
  unfold char bitSign
  split <;> simp

theorem char_sq (l : Dual V) (a : V) : char l a ^ 2 = 1 := by
  rcases char_cases l a with h | h <;> rw [h] <;> norm_num

variable [Fintype V]

scoped instance dualFintype : Fintype (Dual V) := by
  letI : Finite (Dual V) := Finite.of_injective (fun l : Dual V => (l : V → ZMod 2))
    DFunLike.coe_injective
  exact Fintype.ofFinite _

open Classical in
theorem sum_char (a : V) :
    ∑ l : Dual V, char l a = if a = 0 then (Fintype.card (Dual V) : ℝ) else 0 := by
  classical
  by_cases h : a = 0
  · simp [h, char, bitSign]
  · obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) h
    have hchar : char l a = -1 := by simp [char, bitSign, hl, one_ne_zero]
    have he := Equiv.sum_comp (Equiv.addRight l) (fun k : Dual V => char k a)
    simp only [Equiv.coe_addRight, add_char, hchar, mul_neg, mul_one, sum_neg_distrib] at he
    simp only [h, ite_false]
    linarith only [he]

abbrev Action (V H : Type*) [AddCommGroup V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  Multiplicative V →* H ≃ₗᵢ[ℝ] H

variable (U : Action V H)

/-- The spectral component for one character, by a finite signed
group average. Its normalization uses only the cardinal of the dual. -/
def part (l : Dual V) (v : H) : H :=
  (Fintype.card (Dual V) : ℝ)⁻¹ • ∑ a : V, char l a • U (Multiplicative.ofAdd a) v

theorem part_add (l : Dual V) (v w : H) :
    part U l (v + w) = part U l v + part U l w := by
  simp only [part, map_add, smul_add, sum_add_distrib]

theorem part_sub (l : Dual V) (v w : H) :
    part U l (v - w) = part U l v - part U l w := by
  simp only [part, map_sub, smul_sub, sum_sub_distrib]

theorem part_smul (l : Dual V) (c : ℝ) (v : H) :
    part U l (c • v) = c • part U l v := by
  simp only [part, map_smul, smul_sum, smul_smul]
  apply sum_congr rfl
  intro a _
  congr 1
  ring

theorem sum_part (v : H) : ∑ l : Dual V, part U l v = v := by
  classical
  have hcard : (Fintype.card (Dual V) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Dual V) ≠ 0)
  simp only [part, ← smul_sum]
  rw [sum_comm]
  simp_rw [← sum_smul, sum_char, ite_smul, zero_smul]
  rw [sum_eq_single (0 : V)]
  · simp only [ite_true]
    change (Fintype.card (Dual V) : ℝ)⁻¹ •
      (Fintype.card (Dual V) : ℝ) • U 1 v = v
    simp [smul_smul, hcard]
  · intro a _ ha
    simp [ha]
  · simp

theorem act_part (l : Dual V) (b : V) (v : H) :
    U (Multiplicative.ofAdd b) (part U l v) = char l b • part U l v := by
  classical
  simp only [part, map_smul, map_sum, smul_sum, smul_smul]
  have hmul (a : V) : U (Multiplicative.ofAdd b) (U (Multiplicative.ofAdd a) v) =
      U (Multiplicative.ofAdd (a + b)) v := by
    rw [add_comm a b]
    exact DFunLike.congr_fun (map_mul U (Multiplicative.ofAdd b) (Multiplicative.ofAdd a)).symm v
  simp only [hmul]
  have hs := Equiv.sum_comp (Equiv.addRight b) (fun a : V =>
    ((Fintype.card (Dual V) : ℝ)⁻¹ * char l b * char l a) • U (Multiplicative.ofAdd a) v)
  simp only [Equiv.coe_addRight, char_add] at hs
  have hsign (a : V) :
      (Fintype.card (Dual V) : ℝ)⁻¹ * char l b * (char l a * char l b) =
        (Fintype.card (Dual V) : ℝ)⁻¹ * char l a := by
    linear_combination ((Fintype.card (Dual V) : ℝ)⁻¹ * char l a) * char_sq l b
  simp_rw [hsign] at hs
  rw [hs]
  apply sum_congr rfl
  intro a _
  congr 1
  ring

theorem orthogonal_of_eigen {l k : Dual V} (hne : l ≠ k) (v w : H)
    (hv : ∀ a : V, U (Multiplicative.ofAdd a) v = char l a • v)
    (hw : ∀ a : V, U (Multiplicative.ofAdd a) w = char k a • w) :
    ⟪v,w⟫_ℝ = 0 := by
  have ha : ∃ a : V, l a ≠ k a := by
    by_contra! h
    exact hne (LinearMap.ext h)
  obtain ⟨a, ha⟩ := ha
  have he := (U (Multiplicative.ofAdd a)).toLinearIsometry.inner_map_map v w
  change ⟪U (Multiplicative.ofAdd a) v, U (Multiplicative.ofAdd a) w⟫_ℝ = ⟪v,w⟫_ℝ at he
  rw [hv, hw, real_inner_smul_left, real_inner_smul_right] at he
  have hs : char l a * char k a = -1 := by
    unfold char bitSign
    split <;> split <;> norm_num
    · rename_i h₁ h₂
      exact (ha (h₁.trans h₂.symm)).elim
    · rename_i h₁ h₂
      have nonzero_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
        fin_cases x <;> first | rfl | exact (hx rfl).elim
      exact (ha ((nonzero_one _ h₁).trans (nonzero_one _ h₂).symm)).elim
  rw [← mul_assoc, hs] at he
  linarith only [he]

theorem orthogonal_parts {l k : Dual V} (hne : l ≠ k) (v w : H) :
    ⟪part U l v, part U k w⟫_ℝ = 0 :=
  orthogonal_of_eigen U hne _ _ (fun a => act_part U l a _) (fun a => act_part U k a _)

omit [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] in
private theorem inner_sum_diagonal {I : Type*} (s : Finset I) (f g : I → H)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, g j⟫_ℝ = 0) :
    ⟪∑ i ∈ s, f i, ∑ i ∈ s, g i⟫_ℝ = ∑ i ∈ s, ⟪f i, g i⟫_ℝ := by
  classical
  simp only [sum_inner, inner_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_eq_single i
  · intro j hj hji
    exact h j hj i hi hji
  · exact (fun hn => (hn hi).elim)

theorem sum_part_norm_sq (v : H) :
    ∑ l : Dual V, ‖part U l v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [← inner_sum_diagonal univ _ _ (fun _ _ _ _ h => orthogonal_parts U h v v), sum_part]

/-- Mass of a finite spectral event, defined on actual dual functionals. -/
def mass (v : H) (E : Set (Dual V)) : ℝ := by
  classical
  exact ∑ l ∈ univ.filter (· ∈ E), ‖part U l v‖ ^ 2

theorem mass_nonneg (v : H) (E : Set (Dual V)) : 0 ≤ mass U v E := by
  unfold mass
  positivity

theorem mass_univ (v : H) : mass U v Set.univ = ‖v‖ ^ 2 := by
  simpa [mass] using sum_part_norm_sq U v

open Classical in
theorem mass_eq_sum_ite (v : H) (E : Set (Dual V)) :
    mass U v E = ∑ l : Dual V, if l ∈ E then ‖part U l v‖ ^ 2 else 0 := by
  classical
  exact sum_filter _ _

@[simp] theorem mass_empty (v : H) : mass U v ∅ = 0 := by
  classical
  simp [mass_eq_sum_ite]

theorem mass_singleton (v : H) (l : Dual V) : mass U v {l} = ‖part U l v‖ ^ 2 := by
  classical
  rw [mass_eq_sum_ite, sum_eq_single l]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem mass_mono (v : H) {E F : Set (Dual V)} (h : E ⊆ F) :
    mass U v E ≤ mass U v F := by
  classical
  rw [mass_eq_sum_ite, mass_eq_sum_ite]
  apply sum_le_sum
  intro l _
  by_cases he : l ∈ E
  · simp [he, h he]
  · simp only [he, ite_false]
    split <;> positivity

theorem mass_union_of_disjoint (v : H) {E F : Set (Dual V)} (h : Disjoint E F) :
    mass U v (E ∪ F) = mass U v E + mass U v F := by
  classical
  rw [mass_eq_sum_ite, mass_eq_sum_ite, mass_eq_sum_ite, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases he : l ∈ E <;> by_cases hf : l ∈ F <;> simp_all [Set.disjoint_left]

/-- The negative eigenspace of a translation has mass one quarter of
its squared displacement, with the original translation and vector. -/
theorem mass_translation (a : V) (v : H) :
    mass U v {l | l a = 1} = ‖U (Multiplicative.ofAdd a) v - v‖ ^ 2 / 4 := by
  classical
  have hd : U (Multiplicative.ofAdd a) v - v =
      ∑ l : Dual V, (char l a - 1) • part U l v := by
    simp_rw [sub_smul, one_smul, ← act_part U, sum_sub_distrib, ← map_sum, sum_part]
  rw [hd, ← real_inner_self_eq_norm_sq,
    inner_sum_diagonal univ _ _ (by
      intro l _ k _ h
      rw [real_inner_smul_left, real_inner_smul_right, orthogonal_parts U h, mul_zero, mul_zero]),
    mass_eq_sum_ite, sum_div]
  apply sum_congr rfl
  intro l _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hbit : l a = 0 ∨ l a = 1 := by generalize l a = b; fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hbit with h | h <;>
    norm_num [h, char, bitSign, show (0 : ZMod 2) ≠ 1 by decide]; ring


private def eventSign (E : Set (Dual V)) (l : Dual V) : ℝ := by
  classical
  exact if l ∈ E then 1 else -1

omit [Fintype V] in
private theorem eventSign_sq (E : Set (Dual V)) (l : Dual V) : eventSign E l ^ 2 = 1 := by
  classical
  unfold eventSign
  split <;> norm_num

/-- Reflection across the spectral subspace corresponding to an event. -/
def reflect (E : Set (Dual V)) (v : H) : H :=
  ∑ l : Dual V, eventSign E l • part U l v

theorem norm_reflect (E : Set (Dual V)) (v : H) : ‖reflect U E v‖ = ‖v‖ := by
  have hs : ‖reflect U E v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [reflect, ← real_inner_self_eq_norm_sq,
      inner_sum_diagonal univ _ _ (by
        intro l _ k _ h
        rw [real_inner_smul_left, real_inner_smul_right, orthogonal_parts U h, mul_zero, mul_zero])]
    simp_rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
      eventSign_sq, one_mul, real_inner_self_eq_norm_sq]
    exact sum_part_norm_sq U v
  nlinarith [norm_nonneg (reflect U E v), norm_nonneg v]

theorem inner_reflect_eq (E : Set (Dual V)) (v w : H) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ⟪v + w, reflect U E (v - w)⟫_ℝ = 2 * (mass U v E - mass U w E) := by
  classical
  conv_lhs => rw [← sum_part U (v+w)]
  rw [reflect, inner_sum_diagonal univ _ _ (by
    intro l _ k _ h
    rw [real_inner_smul_right, orthogonal_parts U h, mul_zero])]
  have he (l : Dual V) :
      ⟪part U l (v + w), part U l (v - w)⟫_ℝ = ‖part U l v‖ ^ 2 - ‖part U l w‖ ^ 2 := by
    rw [part_add, part_sub, inner_sub_right, inner_add_left, inner_add_left,
      real_inner_comm (part U l w) (part U l v)]
    simp_rw [real_inner_self_eq_norm_sq]
    ring
  simp_rw [real_inner_smul_right, he, mass_eq_sum_ite, ← sum_sub_distrib, mul_sum]
  have hsign (l : Dual V) :
      eventSign E l * (‖part U l v‖ ^ 2 - ‖part U l w‖ ^ 2) =
        2 * ((if l ∈ E then ‖part U l v‖ ^ 2 else 0)
            - (if l ∈ E then ‖part U l w‖ ^ 2 else 0))
          - (‖part U l v‖ ^ 2 - ‖part U l w‖ ^ 2) := by
    by_cases hl : l ∈ E <;> simp [eventSign, hl]; ring
  simp_rw [hsign]
  rw [sum_sub_distrib]
  have hz : ∑ l : Dual V, (‖part U l v‖ ^ 2 - ‖part U l w‖ ^ 2) = 0 := by
    rw [sum_sub_distrib, sum_part_norm_sq, sum_part_norm_sq, hv, hw, sub_self]
  rw [hz, sub_zero]

/-- The sharp Hilbert-vector event discrepancy bound, written as
half the product of the sum and difference lengths. -/
theorem mass_dist_le_product (E : Set (Dual V)) (v w : H) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |mass U v E - mass U w E| ≤ ‖v + w‖ * ‖v - w‖ / 2 := by
  have h := abs_real_inner_le_norm (v+w) (reflect U E (v-w))
  rw [inner_reflect_eq U E v w hv hw, norm_reflect, abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)] at h
  linarith only [h]

/-- Exact real-Hilbert form of the manuscript's square-root bound. -/
theorem mass_dist_le_sqrt (E : Set (Dual V)) (v w : H) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |mass U v E - mass U w E| ≤ Real.sqrt (1 - |⟪v,w⟫_ℝ| ^ 2) := by
  have hs : (‖v + w‖ * ‖v - w‖ / 2)^2 = 1 - |⟪v,w⟫_ℝ| ^ 2 := by
    calc
      _ = ‖v + w‖ ^ 2 * ‖v - w‖ ^ 2 / 4 := by ring
      _ = _ := by rw [norm_add_sq_real, norm_sub_sq_real, hv, hw, sq_abs]; ring
  rw [← hs, Real.sqrt_sq_eq_abs, abs_of_nonneg (show 0 ≤ ‖v + w‖ * ‖v - w‖ / 2 by positivity)]
  exact mass_dist_le_product U E v w hv hw

/-- For unit vectors, total variation of their spectral laws (the
supremum of this discrepancy over events) is bounded by their distance. -/
theorem mass_dist_le (E : Set (Dual V)) (v w : H) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |mass U v E - mass U w E| ≤ ‖v - w‖ := by
  apply (mass_dist_le_product U E v w hv hw).trans
  have h := norm_add_le v w
  rw [hv, hw] at h
  have hh := mul_le_mul_of_nonneg_right h (norm_nonneg (v-w))
  linarith only [hh]


/-- A fixed vector test for the zero spectral component. -/
theorem mass_zero_character_eq_zero (v : H)
    (hv : ∀ w : H, (∀ a : V, U (Multiplicative.ofAdd a) w = w) → ⟪v,w⟫_ℝ = 0) :
    mass U v ({0} : Set (Dual V)) = 0 := by
  classical
  have hf (a : V) : U (Multiplicative.ofAdd a) (part U 0 v) = part U 0 v := by
    rw [act_part]
    simp [char, bitSign]
  have ho := hv _ hf
  have he : ⟪∑ l : Dual V, part U l v, part U 0 v⟫_ℝ = 0 := by
    rw [sum_part]
    exact ho
  rw [sum_inner, sum_eq_single (0 : Dual V)] at he
  · rw [mass_eq_sum_ite, sum_eq_single (0 : Dual V)]
    · simp only [Set.mem_singleton_iff, ← real_inner_self_eq_norm_sq, he, ite_self]
    · intro l _ hl
      simp [hl]
    · simp
  · exact fun l _ hl => orthogonal_parts U hl v v
  · simp

theorem part_of_eigen (l k : Dual V) (v : H)
    (hv : ∀ a : V, U (Multiplicative.ofAdd a) v = char k a • v) :
    part U l v = @ite H (l = k) (Classical.propDecidable _) v 0 := by
  classical
  have hzero (j : Dual V) (hj : j ≠ k) : part U j v = 0 := by
    have hex : ∃ a : V, j a ≠ k a := by
      by_contra! h
      exact hj (LinearMap.ext h)
    obtain ⟨b, hb⟩ := hex
    have hb' : char j b * char k b = -1 := by
      unfold char bitSign
      split <;> split <;> norm_num
      · rename_i h₁ h₂
        exact (hb (h₁.trans h₂.symm)).elim
      · rename_i h₁ h₂
        have nonzero_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
          fin_cases x <;> first | rfl | exact (hx rfl).elim
        exact (hb ((nonzero_one _ h₁).trans (nonzero_one _ h₂).symm)).elim
    have hmove : U (Multiplicative.ofAdd b) (part U j v) = char k b • part U j v := by
      unfold part
      simp only [hv, map_smul, map_sum, smul_sum, smul_smul]
      apply sum_congr rfl
      intro a _
      congr 1
      ring
    rw [act_part] at hmove
    have hscaled := congrArg (fun x : H => char j b • x) hmove
    change char j b • (char j b • part U j v) = char j b • (char k b • part U j v) at hscaled
    rw [smul_smul, smul_smul, ← pow_two, char_sq, hb', one_smul, neg_one_smul] at hscaled
    have hz : (2 : ℝ) • part U j v = 0 := by
      rw [two_smul]
      calc
        _ = part U j v + -(part U j v) := congrArg (fun y => part U j v + y) hscaled
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  by_cases h : l = k
  · subst k
    have hs := sum_part U v
    rw [sum_eq_single l (fun j _ hj => hzero j hj) (by simp)] at hs
    simpa only [ite_true] using hs
  · simp [h, hzero]

theorem part_sum {I : Type*} (s : Finset I) (f : I → H) (l : Dual V) :
    part U l (∑ i ∈ s, f i) = ∑ i ∈ s, part U l (f i) := by
  simp only [part, map_sum, smul_sum]
  rw [sum_comm]

/-- Pull an action back along any binary linear map, including an
inclusion of one finite level into another. -/
def restrictAction (A : Action W H) (j : V →ₗ[ZMod 2] W) : Action V H where
  toFun a := A (Multiplicative.ofAdd (j a.toAdd))
  map_one' := by change A (Multiplicative.ofAdd (j 0)) = 1; rw [map_zero]; exact map_one A
  map_mul' a b := by
    change A (Multiplicative.ofAdd (j (a.toAdd + b.toAdd))) =
      A (Multiplicative.ofAdd (j a.toAdd)) * A (Multiplicative.ofAdd (j b.toAdd))
    rw [map_add]
    exact map_mul A _ _

omit [Fintype V] in
theorem restrictAction_apply (A : Action W H) (j : V →ₗ[ZMod 2] W) (a : V) (v : H) :
    restrictAction A j (Multiplicative.ofAdd a) v = A (Multiplicative.ofAdd (j a)) v := rfl

variable [Fintype W]

open Classical in
theorem part_restrict (A : Action W H) (j : V →ₗ[ZMod 2] W) (l : Dual V) (v : H) :
    part (restrictAction A j) l v = ∑ k : Dual W, if k.comp j = l then part A k v else 0 := by
  classical
  conv_lhs => rw [← sum_part A v]
  rw [part_sum]
  apply sum_congr rfl
  intro k _
  rw [part_of_eigen (restrictAction A j) l (k.comp j)]
  · by_cases he : k.comp j = l
    · simp [he]
    · simp [he, Ne.symm he]
  · intro a
    rw [restrictAction_apply, act_part]
    rfl

open Classical in
theorem part_restrict_norm_sq (A : Action W H) (j : V →ₗ[ZMod 2] W) (v : H) (l : Dual V) :
    ‖part (restrictAction A j) l v‖ ^ 2 =
      ∑ k : Dual W, if k.comp j = l then ‖part A k v‖ ^ 2 else 0 := by
  classical
  rw [part_restrict, ← real_inner_self_eq_norm_sq,
    inner_sum_diagonal univ _ _ (by
      intro a _ b _ hab
      split <;> split <;> simp [orthogonal_parts A hab])]
  apply sum_congr rfl
  intro k _
  by_cases h : k.comp j = l <;> simp [h]

/-- Restriction of the spectral law to a smaller dual is exactly
pushforward along restriction of each character. -/
theorem mass_preimage (A : Action W H) (j : V →ₗ[ZMod 2] W) (v : H) (E : Set (Dual V)) :
    mass (restrictAction A j) v E = mass A v {k | k.comp j ∈ E} := by
  classical
  have hite (l : Dual V) :
      (if l ∈ E then ∑ k : Dual W, if k.comp j = l then ‖part A k v‖ ^ 2 else 0 else 0) =
        ∑ k : Dual W, if l ∈ E then (if k.comp j = l then ‖part A k v‖ ^ 2 else 0) else 0 := by
    by_cases he : l ∈ E <;> simp [he]
  simp_rw [mass_eq_sum_ite, part_restrict_norm_sq, hite]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single (k.comp j)]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

theorem part_intertwine (A : Action V H) (T : H ≃ₗᵢ[ℝ] H)
    (h : ∀ a : V, ∀ x : H, A (Multiplicative.ofAdd a) (T x) = T (U (Multiplicative.ofAdd a) x))
    (l : Dual V) (v : H) :
    part A l (T v) = T (part U l v) := by
  simp only [part, h, map_smul, map_sum]

theorem mass_intertwine (A : Action V H) (T : H ≃ₗᵢ[ℝ] H)
    (h : ∀ a : V, ∀ x : H, A (Multiplicative.ofAdd a) (T x) = T (U (Multiplicative.ofAdd a) x))
    (v : H) (E : Set (Dual V)) :
    mass A (T v) E = mass U v E := by
  simp_rw [mass, part_intertwine U A T h, T.norm_map]

/-- Covariance under a normalizer of the finite level. The left side
uses the inverse image of the event under dual precomposition. -/
theorem mass_covariant (j : V →ₗ[ZMod 2] V) (T : H ≃ₗᵢ[ℝ] H)
    (h : ∀ a : V, ∀ x : H, U (Multiplicative.ofAdd (j a)) (T x) = T (U (Multiplicative.ofAdd a) x))
    (v : H) (E : Set (Dual V)) :
    mass U (T v) {k | k.comp j ∈ E} = mass U v E := by
  rw [← mass_preimage]
  exact mass_intertwine U (restrictAction U j) T h v E

/-- Event discrepancy between two restrictions of the same large-level
law when a shear carries one subspace embedding to the other. -/
theorem mass_dist_of_restrictions (A : Action W H) (i j : V →ₗ[ZMod 2] W)
    (T : H ≃ₗᵢ[ℝ] H)
    (h : ∀ a : V, ∀ x : H,
      A (Multiplicative.ofAdd (j a)) (T x) = T (A (Multiplicative.ofAdd (i a)) x))
    (v : H) (hv : ‖v‖ = 1) (E : Set (Dual V)) :
    |mass A v {k | k.comp j ∈ E} - mass A v {k | k.comp i ∈ E}| ≤ ‖T v - v‖ := by
  rw [← mass_preimage A j, ← mass_preimage A i,
    ← mass_intertwine (restrictAction A i) (restrictAction A j) T h, norm_sub_rev]
  exact mass_dist_le (restrictAction A j) E v (T v) hv (by simpa only [T.norm_map] using hv)

/-- The actual pushforward law of an involutive shear. -/
theorem mass_pushforward_eq (j : V →ₗ[ZMod 2] V) (hj : Function.Involutive j)
    (T : H ≃ₗᵢ[ℝ] H)
    (h : ∀ a : V, ∀ x : H, U (Multiplicative.ofAdd (j a)) (T x) = T (U (Multiplicative.ofAdd a) x))
    (v : H) (E : Set (Dual V)) :
    mass U (T v) E = mass U v {k | k.comp j ∈ E} := by
  rw [← mass_covariant U j T h v]
  congr 1
  ext k
  change k ∈ E ↔ (k.comp j).comp j ∈ E
  have hcomp : (k.comp j).comp j = k := by
    ext a
    change k (j (j a)) = k a
    rw [hj]
  rw [hcomp]

/-- Involution-pushforward discrepancy for every finite spectral event. -/
theorem mass_pushforward_dist_le (j : V →ₗ[ZMod 2] V) (hj : Function.Involutive j)
    (T : H ≃ₗᵢ[ℝ] H)
    (h : ∀ a : V, ∀ x : H, U (Multiplicative.ofAdd (j a)) (T x) = T (U (Multiplicative.ofAdd a) x))
    (v : H) (hv : ‖v‖ = 1) (E : Set (Dual V)) :
    |mass U v E - mass U v {k | k.comp j ∈ E}| ≤ ‖T v - v‖ := by
  rw [← mass_pushforward_eq U j hj T h, norm_sub_rev]
  exact mass_dist_le U E v (T v) hv (by simpa only [T.norm_map] using hv)

/-- Finite integral against the Hilbert spectral law. -/
def expect (v : H) (f : Dual V → ℝ) : ℝ :=
  ∑ k : Dual V, ‖part U k v‖ ^ 2 * f k

theorem expect_const (v : H) (r : ℝ) : expect U v (fun _ => r) = ‖v‖ ^ 2 * r := by
  rw [expect, ← sum_mul, sum_part_norm_sq]

theorem expect_add (v : H) (f g : Dual V → ℝ) :
    expect U v (fun k => f k + g k) = expect U v f + expect U v g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_sub (v : H) (f g : Dual V → ℝ) :
    expect U v (fun k => f k - g k) = expect U v f - expect U v g := by
  simp only [expect, mul_sub, sum_sub_distrib]

theorem expect_mul_left (v : H) (f : Dual V → ℝ) (c : ℝ) :
    expect U v (fun k => c * f k) = c * expect U v f := by
  simp only [expect, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem expect_mono (v : H) {f g : Dual V → ℝ} (h : ∀ k, f k ≤ g k) :
    expect U v f ≤ expect U v g :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (sq_nonneg _)

theorem expect_sum {I : Type*} (s : Finset I) (v : H) (f : I → Dual V → ℝ) :
    expect U v (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, expect U v (f i) := by
  simp only [expect, mul_sum]
  rw [sum_comm]

theorem expect_average {I : Type*} [Fintype I] (v : H) (f : I → Dual V → ℝ) :
    expect U v (fun k => 𝔼 i : I, f i k) = 𝔼 i : I, expect U v (f i) := by
  simp_rw [expect, mul_expect, expect_sum_comm]

theorem expect_restriction (A : Action W H) (j : V →ₗ[ZMod 2] W) (v : H)
    (f : Dual V → ℝ) :
    expect (restrictAction A j) v f = expect A v (fun k => f (k.comp j)) := by
  classical
  simp only [expect, part_restrict_norm_sq, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single (k.comp j)]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

open Classical in
theorem expect_indicator (v : H) (E : Set (Dual V)) :
    expect U v (fun k => if k ∈ E then 1 else 0) = mass U v E := by
  classical
  rw [expect, mass_eq_sum_ite]
  apply sum_congr rfl
  intro k _
  split <;> simp_all

open Classical in
theorem expect_indicator_sub (v : H) (P M : Set (Dual V)) :
    expect U v (fun k => (if k ∈ P then 1 else 0) - (if k ∈ M then 1 else 0)) =
      mass U v P - mass U v M := by
  classical
  simp only [expect, mul_sub, sum_sub_distrib, mass_eq_sum_ite]
  congr 1 <;> apply sum_congr rfl <;> intro k _ <;> split <;> simp_all

open Classical in
/-- The signed drift between two events interchanged by an involutive
shear is at most the shear's displacement, exactly as in Step 2. -/
theorem abs_signed_drift_le (j : V →ₗ[ZMod 2] V) (hj : Function.Involutive j)
    (T : H ≃ₗᵢ[ℝ] H)
    (h : ∀ a : V, ∀ x : H, U (Multiplicative.ofAdd (j a)) (T x) = T (U (Multiplicative.ofAdd a) x))
    (v : H) (hv : ‖v‖ = 1) (P M : Set (Dual V))
    (he : {k | k.comp j ∈ P} = M) :
    |expect U v (fun k => (if k ∈ P then 1 else 0) - (if k ∈ M then 1 else 0))| ≤ ‖T v - v‖ := by
  rw [expect_indicator_sub, ← he]
  exact mass_pushforward_dist_le U j hj T h v hv P

open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection in
/-- The zero-character component is the actual orthogonal projection
onto the finite translation-fixed subspace. -/
theorem part_zero_eq_projection [CompleteSpace H] (v : H) :
    part U 0 v = (fixed U ⊤).starProjection v := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro a _
    change U (Multiplicative.ofAdd a.toAdd) (part U 0 v) = part U 0 v
    rw [act_part]
    simp [char, bitSign]
  · intro w hw
    have hw' (a : V) : U (Multiplicative.ofAdd a) w = char 0 a • w := by
      rw [(mem_fixed U ⊤ w).mp hw _ (Subgroup.mem_top _)]
      simp [char, bitSign]
    have hsum : ⟪v,w⟫_ℝ = ⟪part U 0 v,w⟫_ℝ := by
      conv_lhs => rw [← sum_part U v]
      rw [sum_inner, sum_eq_single (0 : Dual V)]
      · exact fun l _ hl => orthogonal_of_eigen U hl _ _ (fun a => act_part U l a v) hw'
      · simp
    rw [inner_sub_left, hsum, sub_self]

open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection in
theorem mass_zero_eq_projection [CompleteSpace H] (v : H) :
    mass U v ({0} : Set (Dual V)) = ‖(fixed U ⊤).starProjection v‖ ^ 2 := by
  rw [mass_singleton, part_zero_eq_projection]

end HaltingLCS.SpectralRoots.FiniteColumnSpectrum
