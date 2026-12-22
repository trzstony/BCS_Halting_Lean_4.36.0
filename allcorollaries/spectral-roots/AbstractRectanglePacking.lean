import AbstractEJRectangleGap
import CommutingInvolutionGap
import Mathlib.Tactic

/-! Exactly one entry per position in each commuting rectangle,
and the quantitative passage from 18ε for roots to 144qε. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open Papers.LowTotalDegree.BCSHalting
open HilbertSubgroupProjection RootSystem AbstractEJRootBlocks
open Finset
open scoped BigOperators Function

variable {I A G K : Type} [Group G] [Ring A]
variable [RootSystem I A G]
variable (color : I → K) {b c : K} (hbc : b ≠ c)

abbrev Positions (color : I → K) (b c : K) := {i : I // color i = b} × {j : I // color j = c}

def entry (p : Positions color b c) (a : A) : G :=
  root p.1.val p.2.val (fun h => hbc (p.1.property.symm.trans (h ▸ p.2.property))) a

theorem entry_mem (p : Positions color b c) (a : A) : entry color hbc p a ∈ block (A := A) color b c :=
  root_mem_block color _ p.1.property p.2.property a

theorem entry_commute (p q : Positions color b c) (a d : A) :
    Commute (entry color hbc p a) (entry color hbc q d) := by
  unfold entry
  apply root_commute
  · exact fun h => hbc (q.1.property.symm.trans (h.symm ▸ p.2.property))
  · exact fun h => hbc (p.1.property.symm.trans (h.symm ▸ q.2.property))

theorem entry_sq [CharP A 2] (p : Positions color b c) (a : A) :
    entry color hbc p a * entry color hbc p a = 1 := by
  unfold entry
  rw [← root_add, CharTwo.add_self_eq_zero, root_zero]

variable [Fintype I]

open Classical in
def pack (a : Positions color b c → A) : G :=
  univ.noncommProd (fun p => entry color hbc p (a p))
    (fun p _ q _ _ => entry_commute color hbc p q _ _)

theorem pack_add (a d : Positions color b c → A) :
    pack color hbc (a+d) = pack color hbc a * pack color hbc d := by
  classical
  let f := fun p : Positions color b c => entry color hbc p (a p)
  let g := fun p : Positions color b c => entry color hbc p (d p)
  have hf : ((univ : Finset (Positions color b c)) : Set _).Pairwise (Commute on f) :=
    fun p _ q _ _ => entry_commute color hbc p q _ _
  have hg : ((univ : Finset (Positions color b c)) : Set _).Pairwise (Commute on g) :=
    fun p _ q _ _ => entry_commute color hbc p q _ _
  have hgf : ((univ : Finset (Positions color b c)) : Set _).Pairwise (fun p q => Commute (g p) (f q)) :=
    fun p _ q _ _ => entry_commute color hbc p q _ _
  calc
    pack color hbc (a+d) = univ.noncommProd (f*g) (noncommProd_mul_distrib_aux hf hg hgf) := by
      unfold pack
      apply noncommProd_congr rfl
      intro p _
      exact root_add _ _ _ _ _
    _ = pack color hbc a * pack color hbc d := noncommProd_mul_distrib f g hf hg hgf

theorem pack_zero : pack (A := A) color hbc 0 = 1 := by
  classical
  let S : Finset (Positions color b c) := univ
  let f := fun p : Positions color b c => entry color hbc p (0 : A)
  have hc : (S : Set _).Pairwise (Commute on f) :=
    fun p _ q _ _ => entry_commute color hbc p q _ _
  exact (noncommProd_eq_pow_card S f hc 1 (fun p _ => root_zero _ _ _)).trans (one_pow _)

open Classical in
theorem pack_single (p : Positions color b c) (a : A) :
    pack color hbc (Pi.single p a) = entry color hbc p a := by
  classical
  let S : Finset (Positions color b c) := univ
  let f := fun q : Positions color b c => entry color hbc q ((Pi.single p a : Positions color b c → A) q)
  have hc : (S : Set _).Pairwise (Commute on f) :=
    fun x _ y _ _ => entry_commute color hbc x y _ _
  have hc' : (S.erase p : Set _).Pairwise (Commute on f) :=
    fun x _ y _ _ => entry_commute color hbc x y _ _
  have h (q : Positions color b c) (hq : q ∈ S.erase p) : f q = 1 := by
    dsimp only [f]
    rw [Pi.single_eq_of_ne (ne_of_mem_erase hq)]
    exact root_zero _ _ _
  calc
    pack color hbc (Pi.single p a) = (S.erase p).noncommProd f hc' * f p :=
      (noncommProd_erase_mul S (mem_univ p : p ∈ S) f hc).symm
    _ = f p := by rw [noncommProd_eq_pow_card _ _ _ 1 h, one_pow, one_mul]
    _ = _ := by simp only [f, Pi.single_eq_same]

/-- Every abstract rectangular group element has one (not necessarily
unique) coefficient per allowed position. -/
theorem block_exists_pack (g : G) (hg : g ∈ block (A := A) color b c) :
    ∃ a : Positions color b c → A, g = pack color hbc a := by
  classical
  unfold block at hg
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i,j,hij,a,hi,hj,rfl⟩ := hu
    let p : Positions color b c := (⟨i,hi⟩, ⟨j,hj⟩)
    refine ⟨Pi.single p a, ?_⟩
    change entry color hbc p a = _
    exact (pack_single color hbc p a).symm
  | one => exact ⟨0, (pack_zero (A := A) color hbc).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    exact ⟨a+d, (pack_add color hbc _ _).symm⟩
  | inv x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    refine ⟨-a, (eq_inv_of_mul_eq_one_right ?_).symm⟩
    rw [← pack_add, add_neg_cancel, pack_zero]

open Classical in
theorem positions_card_le : Fintype.card (Positions color b c) ≤ (Fintype.card I)^2 := by
  rw [pow_two, ← Fintype.card_prod]
  apply Fintype.card_le_of_injective
    (fun p : Positions color b c => (p.1.val,p.2.val))
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H) [CharP A 2]

include hbc in
theorem rectangle_move (v : H) (ε : ℝ) (hε : 0 ≤ ε)
    (hEntry : ∀ (i j : I) (hij : i ≠ j) (a : A), ‖U (root i j hij a) v - v‖ ≤ ε)
    (g : G) (hg : g ∈ block (A := A) color b c) :
    ‖U g v - v‖ ≤ (Fintype.card I : ℝ) * ε := by
  classical
  obtain ⟨a,rfl⟩ := block_exists_pack color hbc g hg
  have h1 : ‖U (pack color hbc a) v - v‖ ^ 2 ≤
      ∑ p : Positions color b c, ‖U (entry color hbc p (a p)) v - v‖ ^ 2 :=
    commuting_finset_move_sq U univ _ _ (fun p _ => entry_sq color hbc p (a p)) v
  have h2 : (∑ p : Positions color b c, ‖U (entry color hbc p (a p)) v - v‖ ^ 2) ≤
      (Fintype.card (Positions color b c) : ℝ) * ε^2 := by
    calc
      _ ≤ ∑ _ : Positions color b c, ε^2 :=
        sum_le_sum fun p _ => (sq_le_sq₀ (norm_nonneg _) hε).2 (hEntry _ _ _ _)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
  have hsize : (Fintype.card (Positions color b c) : ℝ) ≤ (Fintype.card I : ℝ)^2 := by
    exact_mod_cast positions_card_le (b := b) (c := c) color
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hsize (sq_nonneg ε)))

variable [CompleteSpace H]

/-- §6.1 Step 3 in full: the first-assertion bound 18ε yields the
literal 144qε distance bound, without an elementary matrix quotient. -/
theorem steinberg_distance_from_18
    (color : I → Fin 3) (hSurj : Function.Surjective color) (v : H)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hRoot : ∀ (i j : I) (hij : i ≠ j) (a : A), ‖U (root i j hij a) v - v‖ ≤ 18*ε) :
    ‖(fixed U ⊤)ᗮ.starProjection v‖ ≤ 144*(Fintype.card I : ℝ)*ε := by
  have h := AbstractEJRectangleGap.distance_le_eight (A := A) color U hSurj v
    ((Fintype.card I : ℝ)*(18*ε)) (fun b c hbc g hg =>
      rectangle_move color hbc U v (18*ε) (by positivity) hRoot g hg)
  convert h using 1
  ring

end HaltingLCS.SpectralRoots
