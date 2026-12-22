module

public import Papers.LowTotalDegree.BCSHalting.TilingIdempotents
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic

/-! The translated tile idempotents commute because the translation action
normalizes the smaller subring. No commutativity of the full ring is assumed. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Finset

variable {R U I : Type*} [Ring R] [Group U] [Finite U] [MulSemiringAction U R]
  [Fintype I] [Nonempty I]

set_option maxHeartbeats 350000 in
-- Transport the corner partition and the forbidden products across the action.
theorem periodic_label_of_normalized_corner (e : R) (he : e ≠ 0) (he₂ : e * e = e)
    (A : Subring R) (heA : e ∈ A) (tile : I → R)
    (ht₂ : ∀ i, tile i * tile i = tile i) (ht₁ : ∑ i, tile i = 1)
    (htcomm : ∀ i x, x ∈ A → Commute (tile i) x)
    (htmem : ∀ i, e * tile i ∈ A)
    (hfix : ∀ a : U, a • e = e)
    (hnorm : ∀ (a : U) (x : R), x ∈ A → a • x ∈ A)
    (u v : U) (huv : Commute u v)
    (H V : I → I → Prop)
    (hH : ∀ i j, ¬ H i j → (e * tile i) * (u • (e * tile j)) = 0)
    (hV : ∀ i j, ¬ V i j → (e * tile i) * (v • (e * tile j)) = 0) :
    ∃ (f : ℤ → ℤ → I) (m n : ℕ), 0 < m ∧ 0 < n ∧
      (∀ x y, H (f x y) (f (x + 1) y)) ∧
      (∀ x y, V (f x y) (f x (y + 1))) ∧
      (∀ x y, f (x + (m : ℤ)) y = f x y) ∧
      (∀ x y, f x (y + (n : ℤ)) = f x y) := by
  let q (a : U) (i : I) := a • (e * tile i)
  have heqt (i : I) : Commute e (tile i) := (htcomm i e heA).symm
  have hqe (a : U) (i : I) : Commute (q a i) e := by
    have h₀ : Commute (e * tile i) e := Commute.mul_left (Commute.refl e) (heqt i).symm
    have hh := congrArg (fun x : R => a • x) h₀.eq
    change q a i * e = e * q a i
    simpa only [q, smul_mul', hfix] using hh
  have hq₂ (a : U) (i : I) : q a i * q a i = q a i := by
    have h₀ : (e * tile i) * (e * tile i) = e * tile i := by
      rw [mul_assoc e (tile i), ← mul_assoc (tile i) e, (heqt i).symm.eq,
        mul_assoc e (tile i), ht₂, ← mul_assoc e e, he₂]
    exact (smul_mul' a _ _).symm.trans (congrArg (fun x : R => a • x) h₀)
  have hqe' (a : U) (i : I) : q a i * e = q a i := by
    have h₀ : e * tile i * e = e * tile i := by rw [mul_assoc, (heqt i).symm.eq, ← mul_assoc, he₂]
    have hh := congrArg (fun x : R => a • x) h₀
    simpa only [q, smul_mul', hfix] using hh
  have hqpart (a : U) : ∑ i, q a i = e := by
    simp only [q, ← Finset.smul_sum, ← Finset.mul_sum, ht₁, mul_one, hfix]
  have hcomm (a b : U) (i j : I) : Commute (q a i) (q b j) := by
    have hmem : a⁻¹ • q b j ∈ A := hnorm _ _ (hnorm _ _ (htmem j))
    have hh := congrArg (fun x : R => a • x) (htcomm i _ hmem).eq
    have hh' : Commute (a • tile i) (q b j) := by
      change (a • tile i) * q b j = q b j * (a • tile i)
      simpa only [smul_mul', smul_inv_smul] using hh
    have hq : q a i = e * (a • tile i) := by simp only [q, smul_mul', hfix]
    rw [hq]
    exact Commute.mul_left (hqe b j).symm hh'
  have htransport (a t : U) (i j : I)
      (hh : (e * tile i) * (t • (e * tile j)) = 0) :
      q a i * q (a * t) j = 0 := by
    have h := congrArg (fun x : R => a • x) hh
    simpa only [q, mul_smul, smul_mul', smul_zero] using h
  exact periodic_label_of_corner u v huv e he he₂ q hq₂ hqe' hqpart hcomm H V
    (fun a i j hh => htransport a u i j (hH i j hh))
    (fun a i j hh => htransport a v i j (hV i j hh))

omit [Finite U] [Fintype I] [Nonempty I] in
/-- Translations fixing the corner idempotent and preserving the subring in
both directions form a subgroup. -/
def cornerNormalizer (A : Subring R) (e : R) : Subgroup U where
  carrier := {a | a • e = e ∧ (∀ x ∈ A, a • x ∈ A) ∧ (∀ x ∈ A, a⁻¹ • x ∈ A)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha₀, ha₁, ha₂⟩
    rcases hb with ⟨hb₀, hb₁, hb₂⟩
    exact ⟨by rw [mul_smul, hb₀, ha₀],
      fun x hx => by rw [mul_smul]; exact ha₁ _ (hb₁ _ hx),
      fun x hx => by rw [mul_inv_rev, mul_smul]; exact hb₂ _ (ha₂ _ hx)⟩
  inv_mem' {a} ha := by
    rcases ha with ⟨h, h₁, h₂⟩
    exact ⟨inv_smul_eq_iff.mpr h.symm, h₂, by simpa only [inv_inv] using h₁⟩

omit [Finite U] [Fintype I] [Nonempty I] in
theorem preserves_closure_of_preserves_generators (a : U) (T : Set R)
    (h : ∀ x ∈ T, a • x ∈ Subring.closure T) :
    ∀ x ∈ Subring.closure T, a • x ∈ Subring.closure T := by
  intro x hx
  exact Subring.closure_induction (s := T) (p := fun x _ => a • x ∈ Subring.closure T)
    h (by simp) (by simp)
    (fun x y _ _ hx hy => by rw [smul_add]; exact (Subring.closure T).add_mem hx hy)
    (fun x _ hx => by rw [smul_neg]; exact (Subring.closure T).neg_mem hx)
    (fun x y _ _ hx hy => by rw [smul_mul']; exact (Subring.closure T).mul_mem hx hy)
    hx

omit [Finite U] [Fintype I] [Nonempty I] in
theorem mem_cornerNormalizer_of_generators (a : U) (e : R) (T : Set R)
    (he : a • e = e)
    (hf : ∀ x ∈ T, a • x ∈ Subring.closure T)
    (hb : ∀ x ∈ T, a⁻¹ • x ∈ Subring.closure T) :
    a ∈ cornerNormalizer (Subring.closure T) e :=
  ⟨he, preserves_closure_of_preserves_generators a _ hf,
    preserves_closure_of_preserves_generators a⁻¹ _ hb⟩

theorem periodic_label_of_generators (e : R) (he : e ≠ 0) (he₂ : e * e = e)
    (T : Set R) (heT : e ∈ Subring.closure T) (tile : I → R)
    (ht₂ : ∀ i, tile i * tile i = tile i) (ht₁ : ∑ i, tile i = 1)
    (htcomm : ∀ i x, x ∈ Subring.closure T → Commute (tile i) x)
    (htmem : ∀ i, e * tile i ∈ Subring.closure T)
    (u v : U) (huv : Commute u v)
    (hu : u ∈ cornerNormalizer (Subring.closure T) e)
    (hv : v ∈ cornerNormalizer (Subring.closure T) e)
    (H V : I → I → Prop)
    (hH : ∀ i j, ¬ H i j → (e * tile i) * (u • (e * tile j)) = 0)
    (hV : ∀ i j, ¬ V i j → (e * tile i) * (v • (e * tile j)) = 0) :
    ∃ (f : ℤ → ℤ → I) (m n : ℕ), 0 < m ∧ 0 < n ∧
      (∀ x y, H (f x y) (f (x + 1) y)) ∧
      (∀ x y, V (f x y) (f x (y + 1))) ∧
      (∀ x y, f (x + (m : ℤ)) y = f x y) ∧
      (∀ x y, f x (y + (n : ℤ)) = f x y) := by
  let A := Subring.closure T
  let G : Subgroup U := cornerNormalizer A e
  let _ : MulSemiringAction G R := MulSemiringAction.compHom R G.subtype
  have hu' : Commute (⟨u, hu⟩ : G) ⟨v, hv⟩ := Subtype.ext huv.eq
  exact periodic_label_of_normalized_corner e he he₂ A heT tile ht₂ ht₁ htcomm htmem
    (fun a : G => a.2.1) (fun a : G => a.2.2.1) (⟨u, hu⟩ : G) ⟨v, hv⟩ hu' H V hH hV

omit [Finite U] [Fintype I] [Nonempty I] in
theorem mem_cornerNormalizer_single_moving (a : U) (e w s sInv : R)
    (F : Set R) (he : e ∈ F) (hs : s ∈ F) (hsInv : sInv ∈ F)
    (hfixed : ∀ x ∈ F, a • x = x)
    (hw : a • w = s * w) (hwInv : a⁻¹ • w = sInv * w) :
    a ∈ cornerNormalizer (Subring.closure (insert w F)) e := by
  let T := insert w F
  have hin (x : R) (hx : x ∈ F) : x ∈ Subring.closure T :=
    Subring.subset_closure (Set.mem_insert_of_mem _ hx)
  have hwT : w ∈ Subring.closure T := Subring.subset_closure (Set.mem_insert _ _)
  apply mem_cornerNormalizer_of_generators a e T (hfixed e he)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hF
    · rw [hw]
      exact (Subring.closure T).mul_mem (hin s hs) hwT
    · rw [hfixed x hF]
      exact hin x hF
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hF
    · rw [hwInv]
      exact (Subring.closure T).mul_mem (hin sInv hsInv) hwT
    · rw [show a⁻¹ • x = x from inv_smul_eq_iff.mpr (hfixed x hF).symm]
      exact hin x hF

omit [Fintype I] [Nonempty I] in
theorem commute_closure_of_commute_generators (b : R) (T : Set R)
    (h : ∀ x ∈ T, Commute b x) : ∀ x ∈ Subring.closure T, Commute b x := by
  intro x hx
  exact Subring.closure_induction (s := T) (p := fun x _ => Commute b x)
    h (Commute.zero_right _) (Commute.one_right _)
    (fun x y _ _ hx hy => Commute.add_right hx hy)
    (fun x _ hx => Commute.neg_right hx)
    (fun x y _ _ hx hy => Commute.mul_right hx hy) hx

omit [Finite U] [Fintype I] [Nonempty I] in
theorem inverse_translation_of_corner_inverse (a : U) (b w s sInv : R)
    (hs : sInv * s = b) (hbw : b * w = w) (hfix : a • sInv = sInv)
    (hmove : a • w = s * w) :
    a⁻¹ • w = sInv * w := by
  apply inv_smul_eq_iff.mpr
  rw [smul_mul', hfix, hmove, ← mul_assoc, hs, hbw]

/-- Main.tex finite image to periodic tiling, in terms of the represented
generators. The distinguished corner need not be a central corner. -/
theorem periodic_label_of_corner_generators (e b w : R) (he : e ≠ 0) (he₂ : e * e = e)
    (F : Set R) (heF : e ∈ F) (hwb : b * w = w)
    (u v : U) (huv : Commute u v) (s₁ s₂ r₁ r₂ : R)
    (hs₁ : s₁ ∈ F) (hs₂ : s₂ ∈ F) (hr₁ : r₁ ∈ F) (hr₂ : r₂ ∈ F)
    (hi₁ : r₁ * s₁ = b) (hi₂ : r₂ * s₂ = b)
    (huF : ∀ x ∈ F, u • x = x) (hvF : ∀ x ∈ F, v • x = x)
    (huw : u • w = s₁ * w) (hvw : v • w = s₂ * w)
    (tile link : I → R) (ht₂ : ∀ i, tile i * tile i = tile i)
    (ht₁ : ∑ i, tile i = 1) (hlink : ∀ i, link i ∈ F)
    (hprod : ∀ i, e * tile i = link i * w)
    (htF : ∀ i x, x ∈ F → Commute (tile i) x)
    (htw : ∀ i, Commute (tile i) w)
    (H V : I → I → Prop)
    (hH : ∀ i j, ¬ H i j → (e * tile i) * (u • (e * tile j)) = 0)
    (hV : ∀ i j, ¬ V i j → (e * tile i) * (v • (e * tile j)) = 0) :
    ∃ (f : ℤ → ℤ → I) (m n : ℕ), 0 < m ∧ 0 < n ∧
      (∀ x y, H (f x y) (f (x + 1) y)) ∧
      (∀ x y, V (f x y) (f x (y + 1))) ∧
      (∀ x y, f (x + (m : ℤ)) y = f x y) ∧
      (∀ x y, f x (y + (n : ℤ)) = f x y) := by
  let T := insert w F
  have heT : e ∈ Subring.closure T := Subring.subset_closure (Set.mem_insert_of_mem _ heF)
  have htcomm (i : I) : ∀ x ∈ Subring.closure T, Commute (tile i) x := by
    apply commute_closure_of_commute_generators
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hh
    · exact htw i
    · exact htF i x hh
  have htmem (i : I) : e * tile i ∈ Subring.closure T := by
    rw [hprod]
    exact (Subring.closure T).mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ (hlink i)))
      (Subring.subset_closure (Set.mem_insert _ _))
  have hu := mem_cornerNormalizer_single_moving u e w s₁ r₁ F heF hs₁ hr₁ huF huw
    (inverse_translation_of_corner_inverse u b w s₁ r₁ hi₁ hwb (huF r₁ hr₁) huw)
  have hv := mem_cornerNormalizer_single_moving v e w s₂ r₂ F heF hs₂ hr₂ hvF hvw
    (inverse_translation_of_corner_inverse v b w s₂ r₂ hi₂ hwb (hvF r₂ hr₂) hvw)
  exact periodic_label_of_generators e he he₂ T heT tile ht₂ ht₁ htcomm htmem u v huv hu hv
    H V hH hV

omit [Fintype I] [Nonempty I] in
def ringUnitConj (u : Rˣ) (x : R) : R := (u : R) * x * (↑u⁻¹ : R)

theorem periodic_label_of_finite_ring_image [Finite R] (e b w : R) (he : e ≠ 0) (he₂ : e * e = e)
    (F : Set R) (heF : e ∈ F) (hwb : b * w = w)
    (u v : Rˣ) (huv : Commute u v) (s₁ s₂ r₁ r₂ : R)
    (hs₁ : s₁ ∈ F) (hs₂ : s₂ ∈ F) (hr₁ : r₁ ∈ F) (hr₂ : r₂ ∈ F)
    (hi₁ : r₁ * s₁ = b) (hi₂ : r₂ * s₂ = b)
    (huF : ∀ x ∈ F, ringUnitConj u x = x) (hvF : ∀ x ∈ F, ringUnitConj v x = x)
    (huw : ringUnitConj u w = s₁ * w) (hvw : ringUnitConj v w = s₂ * w)
    (tile link : I → R) (ht₂ : ∀ i, tile i * tile i = tile i)
    (ht₁ : ∑ i, tile i = 1) (hlink : ∀ i, link i ∈ F)
    (hprod : ∀ i, e * tile i = link i * w)
    (htF : ∀ i x, x ∈ F → Commute (tile i) x)
    (htw : ∀ i, Commute (tile i) w)
    (H V : I → I → Prop)
    (hH : ∀ i j, ¬ H i j → (e * tile i) * (e * ringUnitConj u (tile j)) = 0)
    (hV : ∀ i j, ¬ V i j → (e * tile i) * (e * ringUnitConj v (tile j)) = 0) :
    ∃ (f : ℤ → ℤ → I) (m n : ℕ), 0 < m ∧ 0 < n ∧
      (∀ x y, H (f x y) (f (x + 1) y)) ∧
      (∀ x y, V (f x y) (f x (y + 1))) ∧
      (∀ x y, f (x + (m : ℤ)) y = f x y) ∧
      (∀ x y, f x (y + (n : ℤ)) = f x y) := by
  let : Finite (ConjAct Rˣ) := Finite.of_equiv Rˣ ConjAct.ofConjAct.symm.toEquiv
  let u' := ConjAct.toConjAct u
  let v' := ConjAct.toConjAct v
  have hcomm : Commute u' v' := by
    change ConjAct.toConjAct u * ConjAct.toConjAct v =
      ConjAct.toConjAct v * ConjAct.toConjAct u
    rw [← ConjAct.toConjAct_mul, ← ConjAct.toConjAct_mul, huv.eq]
  have hcon (a : Rˣ) (x : R) : ConjAct.toConjAct a • x = ringUnitConj a x := by
    simp only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, ringUnitConj]
  exact periodic_label_of_corner_generators e b w he he₂ F heF hwb u' v' hcomm
    s₁ s₂ r₁ r₂ hs₁ hs₂ hr₁ hr₂ hi₁ hi₂
    (fun x hx => (hcon u x).trans (huF x hx)) (fun x hx => (hcon v x).trans (hvF x hx))
    ((hcon u w).trans huw) ((hcon v w).trans hvw) tile link ht₂ ht₁ hlink hprod htF htw H V
    (fun i j h => by rw [smul_mul', hcon, hcon, huF e heF]; exact hH i j h)
    (fun i j h => by rw [smul_mul', hcon, hcon, hvF e heF]; exact hV i j h)

end Papers.LowTotalDegree.BCSHalting
