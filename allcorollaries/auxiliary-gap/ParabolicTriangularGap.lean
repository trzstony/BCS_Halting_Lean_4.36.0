import ThreeBlockMovement
import RootUniformGap
import Mathlib.Tactic

/-! The triangular group and displacement bound for the actual ordered
root system. Roots are prescribed only from an earlier color to a
later color or within one color; every chain used below is ordered. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace HaltingLCS.AuxiliaryGap.Parabolic

open Papers.LowTotalDegree.BCSHalting
open HilbertSubgroupProjection Finset
open HaltingLCS.SpectralRoots (realRootAction same_fixed_projection)
open HaltingLCS.SpectralRoots.ColumnStabilizerMovement
  (Aq Lq move_commutator move_noncommProd fixed_distance_of_uniform_move)
open scoped BigOperators Pointwise Function

noncomputable section

class OrderedRoots (I A : Type) (G : outParam Type) (color : outParam (I → Fin 3))
    [Group G] [Ring A] where
  entry (i j : I) (hij : i ≠ j) (h : color i ≤ color j) (a : A) : G
  zero (i j : I) (hij : i ≠ j) (h : color i ≤ color j) : entry i j hij h 0 = 1
  add (i j : I) (hij : i ≠ j) (h : color i ≤ color j) (a b : A) :
    entry i j hij h (a+b) = entry i j hij h a * entry i j hij h b
  commute (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (h₁ : color i ≤ color j) (h₂ : color k ≤ color l) (hjk : j ≠ k) (hli : l ≠ i) (a b : A) :
    Commute (entry i j hij h₁ a) (entry k l hkl h₂ b)
  chain (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h₁ : color i ≤ color j) (h₂ : color j ≤ color k) (a b : A) :
    EJClassTwoAngle.commutator (entry i j hij h₁ a) (entry j k hjk h₂ b) =
      entry i k hik (h₁.trans h₂) (a*b)

section Roots

variable {I A G : Type} [Group G] [Ring A] {color : I → Fin 3}
variable [OrderedRoots I A G color]

/-- The identity dummy on disallowed pairs is used only for convenient
notation; there is no chain law on disallowed pairs. -/
def root (i j : I) (hij : i ≠ j) (a : A) : G :=
  if h : color i ≤ color j then OrderedRoots.entry i j hij h a else 1

theorem root_allowed {i j : I} (hij : i ≠ j) (h : color i ≤ color j) (a : A) :
    (root i j hij a : G) = OrderedRoots.entry i j hij h a := dite_eq_left h

theorem root_zero (i j : I) (hij : i ≠ j) : (root i j hij (0 : A) : G) = 1 := by
  by_cases h : color i ≤ color j
  · rw [root_allowed hij h, OrderedRoots.zero]
  · exact dite_eq_right h

theorem root_add (i j : I) (hij : i ≠ j) (a b : A) :
    (root i j hij (a+b) : G) = root i j hij a * root i j hij b := by
  by_cases h : color i ≤ color j
  · simp only [root_allowed hij h, OrderedRoots.add]
  · simp [root, h]

theorem root_commute (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : A) :
    Commute (root i j hij a : G) (root k l hkl b) := by
  by_cases h₁ : color i ≤ color j <;> by_cases h₂ : color k ≤ color l
  · simpa only [root_allowed hij h₁, root_allowed hkl h₂] using
      OrderedRoots.commute i j k l hij hkl h₁ h₂ hjk hli a b
  · exact (show Commute (root i j hij a : G) 1 from Commute.one_right _)
      |> fun he => by simpa only [root, dite_eq_right h₂] using he
  · exact (show Commute 1 (root k l hkl b : G) from Commute.one_left _)
      |> fun he => by simpa only [root, dite_eq_right h₁] using he
  · simp [root, h₁, h₂]

theorem root_chain {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h₁ : color i ≤ color j) (h₂ : color j ≤ color k) (a b : A) :
    EJClassTwoAngle.commutator (root i j hij a : G) (root j k hjk b) = root i k hik (a*b) := by
  simpa only [root_allowed hij h₁, root_allowed hjk h₂, root_allowed hik (h₁.trans h₂)] using
    OrderedRoots.chain i j k hij hjk hik h₁ h₂ a b

end Roots

variable {I A G : Type} [Group G] [Ring A]
variable (color : I → Fin 3) [OrderedRoots I A G color]

def blockRoots (b c : Fin 3) : Set G :=
  {g | ∃ (i j : I) (hij : i ≠ j) (a : A), color i = b ∧ color j = c ∧
    g = root i j hij a}

def block (b c : Fin 3) : Subgroup G := Subgroup.closure (blockRoots (A := A) color b c)

theorem root_mem_block {b c : Fin 3} {i j : I} (hij : i ≠ j)
    (hi : color i = b) (hj : color j = c) (a : A) :
    root i j hij a ∈ block (A := A) color b c :=
  Subgroup.subset_closure ⟨i, j, hij, a, hi, hj, rfl⟩

theorem block_commute {b c e f : Fin 3} (hce : c ≠ e) (hfb : f ≠ b)
    (g : G) (hg : g ∈ block (A := A) color b c)
    (u : G) (hu : u ∈ block (A := A) color e f) : Commute g u := by
  have hg' : g ∈ Subgroup.centralizer (blockRoots (G := G) (A := A) color e f) := by
    revert hg
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hij, a, hi, hj, rfl⟩
    change root i j hij a ∈ Subgroup.centralizer (blockRoots (A := A) color e f)
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨k, l, hkl, d, hk, hl, rfl⟩
    symm
    exact root_commute i j k l hij hkl (fun he => hce (hj.symm.trans (he ▸ hk)))
      (fun he => hfb (hl.symm.trans (he ▸ hi))) a d
  have h : block (G := G) (A := A) color e f ≤ Subgroup.centralizer {g} := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    change a ∈ Subgroup.centralizer {g}
    rw [Subgroup.mem_centralizer_iff]
    rintro _ (rfl : _ = _)
    exact ((Subgroup.mem_centralizer_iff.mp hg') a ha).symm
  exact (Subgroup.mem_centralizer_iff.mp (h hu)) g (Set.mem_singleton g)

theorem block_center_le_vertex
    {b c e : Fin 3} (hbc : b ≠ c) (hce : c ≠ e) (hBC : b ≤ c) (hCE : c ≤ e) (j : I) (hj : color j = c) :
    block (G := G) (A := A) color b e ≤ block (A := A) color b c ⊔ block (A := A) color c e := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, k, hik, a, hi, hk, rfl⟩
  have hij : i ≠ j := fun h => hbc (hi.symm.trans (h ▸ hj))
  have hjk : j ≠ k := fun h => hce (hj.symm.trans (h ▸ hk))
  let V := block (G := G) (A := A) color b c ⊔ block (A := A) color c e
  change root i k hik a ∈ V
  have h1 : root i j hij a ∈ V :=
    (le_sup_left : block (A := A) color b c ≤ V) (root_mem_block (A := A) color hij hi hj a)
  have h2 : root j k hjk (1 : A) ∈ V :=
    (le_sup_right : block (A := A) color c e ≤ V) (root_mem_block (A := A) color hjk hj hk 1)
  rw [← mul_one a, ← root_chain hij hjk hik (by simpa only [hi,hj] using hBC)
    (by simpa only [hj,hk] using hCE)]
  exact V.mul_mem (V.mul_mem (V.mul_mem h1 h2) (V.inv_mem h1)) (V.inv_mem h2)

theorem block_normalizes_of_separated {b c e f : Fin 3} (hce : c ≠ e) (hfb : f ≠ b) :
    block (G := G) (A := A) color b c ≤ Subgroup.normalizer (block (G := G) (A := A) color e f : Set _) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro u
  constructor
  · intro hu
    have he := (block_commute (A := A) color hce hfb g hg u hu).eq
    rw [he, mul_assoc, mul_inv_cancel, mul_one]
    exact hu
  · intro hu
    have he := (block_commute (A := A) color hce hfb g hg (g * u * g⁻¹) hu).eq
    have he' : g * u * g⁻¹ = u := by
      apply mul_left_cancel (a := g)
      rw [he]
      group
    rwa [he'] at hu

/-- The first edge block normalizes the subgroup generated by the
other edge block and the central block, in characteristic two. -/
theorem block_normalizes_neighbor_center [CharP A 2]
    {b c e : Fin 3} (hbc : b ≠ c) (_hce : c ≠ e) (hbe : b ≠ e) (hBC : b ≤ c) (hCE : c ≤ e) :
    block (G := G) (A := A) color b c ≤
      Subgroup.normalizer ((block (G := G) (A := A) color c e ⊔ block (A := A) color b e : Subgroup _) : Set _) := by
  let Y := block (G := G) (A := A) color c e
  let Z := block (G := G) (A := A) color b e
  let N := Y ⊔ Z
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, j, hij, a, hi, hj, rfl⟩
  let g := root i j hij a
  change g ∈ Subgroup.normalizer (N : Set _)
  have g2 : g * g = 1 := by
    dsimp [g]
    rw [← root_add, CharTwo.add_self_eq_zero, root_zero]
  have gfwd : ∀ u ∈ N, g * u * g⁻¹ ∈ N := by
    let M := N.comap (MulAut.conj g).toMonoidHom
    suffices h : N ≤ M by
      intro u hu
      exact h hu
    apply sup_le
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨k, l, hkl, s, hk, hl, rfl⟩
      change g * root k l hkl s * g⁻¹ ∈ N
      have hu : root k l hkl s ∈ N :=
        (le_sup_left : Y ≤ N) (root_mem_block (A := A) color hkl hk hl s)
      have hli : l ≠ i := fun h => hbe (hi.symm.trans (h ▸ hl))
      by_cases hjk : j = k
      · subst k
        have h1 : root i l hli.symm (a * s) ∈ N :=
          (le_sup_right : Z ≤ N) (root_mem_block (A := A) color hli.symm hi hl _)
        have he := root_chain hij hkl hli.symm (by simpa only [hi,hj] using hBC)
          (by simpa only [hj,hl] using hCE) a s
        change EJClassTwoAngle.commutator g (root j l hkl s) = _ at he
        have hf : g * root j l hkl s * g⁻¹ =
            EJClassTwoAngle.commutator g (root j l hkl s) * root j l hkl s := by
          unfold EJClassTwoAngle.commutator
          group
        rw [hf, he]
        exact N.mul_mem h1 hu
      · have he := root_commute i j k l hij hkl hjk hli a s
        change g * root k l hkl s = root k l hkl s * g at he
        rw [he, mul_assoc, mul_inv_cancel, mul_one]
        exact hu
    · intro u hu
      have hgZ : g ∈ Subgroup.normalizer (Z : Set _) :=
        block_normalizes_of_separated (A := A) color hbc.symm hbe.symm
          (root_mem_block (A := A) color hij hi hj a)
      exact (le_sup_right : Z ≤ N) ((Subgroup.mem_normalizer_iff.mp hgZ u).1 hu)
  rw [Subgroup.mem_normalizer_iff]
  intro u
  refine ⟨gfwd u, fun h => ?_⟩
  have he : g * (g * u * g⁻¹) * g⁻¹ = u := by
    calc
      _ = (g * g) * u * (g * g)⁻¹ := by group
      _ = u := by rw [g2, inv_one, one_mul, mul_one]
  simpa only [he] using gfwd _ h

theorem vertex_factors [CharP A 2] {b c e : Fin 3} (hbc : b ≠ c) (hce : c ≠ e) (hbe : b ≠ e) (hBC : b ≤ c) (hCE : c ≤ e)
    (j : I) (hj : color j = c) (g : G)
    (hg : g ∈ block (A := A) color b c ⊔ block (A := A) color c e) :
    ∃ x ∈ block (A := A) color b c, ∃ y ∈ block (A := A) color c e,
      ∃ z ∈ block (A := A) color b e, g = x * y * z := by
  let X := block (A := A) color b c
  let Y := block (A := A) color c e
  let Z := block (A := A) color b e
  have hh : X ⊔ Y = X ⊔ (Y ⊔ Z) := by
    apply le_antisymm
    · exact sup_le le_sup_left (le_sup_left.trans le_sup_right)
    · exact sup_le le_sup_left
        (sup_le le_sup_right (block_center_le_vertex (A := A) color hbc hce hBC hCE j hj))
  have hz : Y ≤ Subgroup.normalizer (Z : Set G) :=
    block_normalizes_of_separated (A := A) color hbe.symm hce.symm
  have hn : X ≤ Subgroup.normalizer ((Y ⊔ Z : Subgroup G) : Set G) :=
    block_normalizes_neighbor_center (A := A) color hbc hce hbe hBC hCE
  change g ∈ ((X ⊔ Y : Subgroup G) : Set G) at hg
  rw [hh, Subgroup.coe_mul_of_left_le_normalizer_right X (Y ⊔ Z) hn] at hg
  obtain ⟨x, hx, w, hw, rfl⟩ := hg
  change w ∈ ((Y ⊔ Z : Subgroup G) : Set G) at hw
  rw [Subgroup.coe_mul_of_left_le_normalizer_right Y Z hz] at hw
  obtain ⟨y, hy, z, hz', rfl⟩ := hw
  exact ⟨x, hx, y, hy, z, hz', (mul_assoc _ _ _).symm⟩

variable [CharP A 2]

def triangular : Subgroup G :=
  block (A := A) color 1 1 ⊔ (block (A := A) color 0 1 ⊔ block (A := A) color 1 2)

/-- A same-color diagonal block normalizes every rectangular block.
When a root conjugates a neighboring rectangular root, the possible
commutator has exactly the same rectangular pair of colors. -/
theorem diagonal_normalizes_block (d b c : Fin 3) (hbc : b ≠ c) (hBC : b ≤ c) :
    block (G := G) (A := A) color d d ≤
      Subgroup.normalizer (block (G := G) (A := A) color b c : Set G) := by
  let N := block (G := G) (A := A) color b c
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨k,l,hkl,a,hk,hl,rfl⟩
  let y := root k l hkl a
  have hfwd (x : G) (hx : x ∈ N) : y * x * y⁻¹ ∈ N := by
    change x ∈ Subgroup.closure _ at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,j,hij,s,hi,hj,rfl⟩ := hx
      have hx : root i j hij s ∈ N := root_mem_block color hij hi hj s
      by_cases hli : l = i
      · subst i
        have hkb := hk.trans (hl.symm.trans hi)
        have hkj : k ≠ j := fun h => hbc (hkb.symm.trans (h ▸ hj))
        have hc : root k j hkj (a*s) ∈ N := root_mem_block color hkj hkb hj _
        change y * root l j hij s * y⁻¹ ∈ N
        rw [show y * root l j hij s * y⁻¹ =
          EJClassTwoAngle.commutator y (root l j hij s) * root l j hij s by
            unfold EJClassTwoAngle.commutator; group]
        change EJClassTwoAngle.commutator (root k l hkl a) (root l j hij s) *
          root l j hij s ∈ N
        rw [root_chain hkl hij hkj (by simp [hk,hl]) (by simpa only [hi,hj] using hBC)]
        exact N.mul_mem hc hx
      · by_cases hjk : j = k
        · subst j
          have hlc := hl.trans (hk.symm.trans hj)
          have hil : i ≠ l := Ne.symm hli
          have hc : root i l hil (s*a) ∈ N := root_mem_block color hil hi hlc _
          change y * root i k hij s * y⁻¹ ∈ N
          rw [show y * root i k hij s * y⁻¹ =
            (EJClassTwoAngle.commutator (root i k hij s) y)⁻¹ * root i k hij s by
              unfold EJClassTwoAngle.commutator; group]
          change (EJClassTwoAngle.commutator (root i k hij s) (root k l hkl a))⁻¹ *
            root i k hij s ∈ N
          rw [root_chain hij hkl hil (by simpa only [hi,hj] using hBC) (by simp [hk,hl])]
          exact N.mul_mem (N.inv_mem hc) hx
        · have hcomm : Commute y (root i j hij s) :=
            root_commute k l i j hkl hij hli hjk a s
          rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
          exact hx
    | one => simp
    | mul x z _ _ hx hz =>
      rw [show y * (x*z) * y⁻¹ = (y*x*y⁻¹)*(y*z*y⁻¹) by group]
      exact N.mul_mem hx hz
    | inv x _ hx =>
      rw [show y * x⁻¹ * y⁻¹ = (y*x*y⁻¹)⁻¹ by group]
      exact N.inv_mem hx
  change y ∈ Subgroup.normalizer (N : Set G)
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨hfwd x, fun hx => ?_⟩
  have hy : y*y = 1 := by dsimp [y]; rw [← root_add, CharTwo.add_self_eq_zero, root_zero]
  have he : y * (y*x*y⁻¹) * y⁻¹ = x := by
    calc
      _ = (y*y)*x*(y*y)⁻¹ := by group
      _ = x := by rw [hy, inv_one, one_mul, mul_one]
  simpa only [he] using hfwd _ hx

theorem triangular_eq_all_three (j : I) (hj : color j = 1) :
    triangular (A := A) color =
      block (A := A) color 1 1 ⊔
        (block (A := A) color 0 1 ⊔ block (A := A) color 1 2 ⊔ block (A := A) color 0 2) := by
  unfold triangular
  rw [sup_eq_left.mpr (block_center_le_vertex (A := A) color (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide) j hj)]

theorem central_rectangle_commutes (z : G) (hz : z ∈ block (A := A) color 0 2)
    (g : G) (hg : g ∈ triangular (A := A) color) : Commute z g := by
  have h (b c : Fin 3) (hb : (2 : Fin 3) ≠ b) (hc : c ≠ 0) :
      block (A := A) color b c ≤ Subgroup.centralizer ({z} : Set G) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    have he : a = z := Set.mem_singleton_iff.mp ha
    subst a
    exact (block_commute color hb hc z hz x hx).eq
  exact (Subgroup.mem_centralizer_iff.mp
    ((sup_le (h 1 1 (by decide) (by decide))
      (sup_le (h 0 1 (by decide) (by decide)) (h 1 2 (by decide) (by decide)))) hg))
      z (Set.mem_singleton z)

/-- The (1,3) block is already generated by the two neighboring
upper blocks; every element of the triangular subgroup is collected
as a diagonal factor followed by the three rectangular factors. -/
theorem triangular_factors (j : I) (hj : color j = 1)
    (g : G) (hg : g ∈ triangular (A := A) color) :
    ∃ d ∈ block (A := A) color 1 1, ∃ x ∈ block (A := A) color 0 1,
      ∃ y ∈ block (A := A) color 1 2, ∃ z ∈ block (A := A) color 0 2,
        g = d * (x*y*z) := by
  let Q := block (G := G) (A := A) color 1 1
  let X := block (G := G) (A := A) color 0 1
  let Y := block (G := G) (A := A) color 1 2
  have hd : Q ≤ Subgroup.normalizer (↑(X ⊔ Y) : Set G) :=
    (le_inf (diagonal_normalizes_block color 1 0 1 (by decide) (by decide))
      (diagonal_normalizes_block color 1 1 2 (by decide) (by decide))).trans
      (Subgroup.inf_normalizer_le_normalizer_sup X Y)
  change g ∈ ((Q ⊔ (X ⊔ Y) : Subgroup G) : Set G) at hg
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hd] at hg
  obtain ⟨d,hd,w,hw,rfl⟩ := hg
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ :=
    vertex_factors color (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide) j hj w hw
  exact ⟨d,hd,x,hx,y,hy,z,hz,rfl⟩

section Packing

variable {b c : Fin 3} (hbc : b ≠ c)

abbrev Positions (color : I → Fin 3) (b c : Fin 3) := {i : I // color i = b} × {j : I // color j = c}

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

theorem entry_sq (p : Positions color b c) (a : A) :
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

end Packing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)
variable [Fintype I]

open Classical in
theorem rectangle_move_linear (b c : Fin 3) (hbc : b ≠ c) (v : H) (B : ℝ)
    (he : ∀ i j : I, ∀ hij : i ≠ j, color i = b → color j = c → ∀ a : A,
      ‖U (root i j hij a) v - v‖ ≤ B)
    (g : G) (hg : g ∈ block (A := A) color b c) :
    ‖U g v - v‖ ≤ (Fintype.card {i : I // color i = b} : ℝ) *
      (Fintype.card {j : I // color j = c} : ℝ) * B := by
  classical
  obtain ⟨a,rfl⟩ := block_exists_pack color hbc g hg
  unfold pack
  refine (move_noncommProd U _ _ _ v).trans ?_
  have ht (p : Positions color b c) : ‖U (entry color hbc p (a p)) v - v‖ ≤ B :=
    he p.1.val p.2.val _ p.1.property p.2.property (a p)
  refine (sum_le_sum (fun p _ => ht p)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc (f : Fintype (Positions color b c)) :
      (@Finset.univ _ f).card = Fintype.card {i : I // color i = b} *
        Fintype.card {j : I // color j = c} := by
    rw [@Finset.card_univ _ f, ← Fintype.card_prod]
    exact congrArg (fun e : Fintype (Positions color b c) => @Fintype.card _ e)
      (Subsingleton.elim _ _)
  rw [hc, Nat.cast_mul]


abbrev Row (b : Fin 3) := {i : I // color i = b}

def budget (r q : ℕ) : ℝ := Aq q + q * ((r : ℝ) + 1) * Lq q + r * (2 * Lq q + 2)

open Classical in
theorem triangular_move_from_diagonal
    (hq : 3 ≤ Fintype.card (Row color 1)) (hLast : Fintype.card (Row color 2) = 1)
    (v : H) (ε : ℝ)
    (hUnitL : ∀ i j : I, ∀ hij : i ≠ j, color i = 0 → color j = 1 →
      ‖U (root i j hij (1 : A)) v - v‖ ≤ ε)
    (hUnitR : ∀ i j : I, ∀ hij : i ≠ j, color i = 1 → color j = 2 →
      ‖U (root i j hij (1 : A)) v - v‖ ≤ ε)
    (hDiag : ∀ g ∈ block (A := A) color 1 1, ‖U g v - v‖ ≤ Aq (Fintype.card (Row color 1)) * ε)
    (g : G) (hg : g ∈ triangular (A := A) color) :
    ‖U g v - v‖ ≤ budget (Fintype.card (Row color 0)) (Fintype.card (Row color 1)) * ε := by
  classical
  have hq' : 1 < Fintype.card (Row color 1) := by omega
  let _ : Nontrivial (Row color 1) := Fintype.one_lt_card_iff_nontrivial.1 hq'
  let m : Row color 1 := Classical.choice inferInstance
  let L := Lq (Fintype.card (Row color 1))
  have heL (i j : I) (hij : i ≠ j) (hi : color i = 0) (hj : color j = 1) (a : A) :
      ‖U (root i j hij a) v - v‖ ≤ L * ε := by
    obtain ⟨l,hl⟩ := exists_ne (⟨j,hj⟩ : Row color 1)
    have hlj : l.val ≠ j := fun h => hl (Subtype.ext h)
    have hil : i ≠ l.val := fun h => (by decide : (0 : Fin 3) ≠ 1) (hi.symm.trans (h ▸ l.property))
    have h₁ := hUnitL _ _ hil hi l.property
    have h₂ := hDiag (root l.val j hlj a) (root_mem_block color hlj l.property hj a)
    have h := move_commutator U (root i l.val hil (1 : A)) (root l.val j hlj a) v
    rw [root_chain hil hlj hij (by simp [hi,l.property]) (by simp [l.property,hj]), one_mul] at h
    dsimp only [L, Lq]
    linarith only [h,h₁,h₂]
  have heR (i j : I) (hij : i ≠ j) (hi : color i = 1) (hj : color j = 2) (a : A) :
      ‖U (root i j hij a) v - v‖ ≤ L * ε := by
    obtain ⟨l,hl⟩ := exists_ne (⟨i,hi⟩ : Row color 1)
    have hil : i ≠ l.val := fun h => hl (Subtype.ext h.symm)
    have hlj : l.val ≠ j := fun h => (by decide : (1 : Fin 3) ≠ 2) (l.property.symm.trans (h ▸ hj))
    have h₁ := hDiag (root i l.val hil a) (root_mem_block color hil hi l.property a)
    have h₂ := hUnitR _ _ hlj l.property hj
    have h := move_commutator U (root i l.val hil a) (root l.val j hlj (1 : A)) v
    rw [root_chain hil hlj hij (by simp [hi,l.property]) (by simp [l.property,hj]), mul_one] at h
    dsimp only [L, Lq]
    linarith only [h,h₁,h₂]
  have heC (i j : I) (hij : i ≠ j) (hi : color i = 0) (hj : color j = 2) (a : A) :
      ‖U (root i j hij a) v - v‖ ≤ (2 * L + 2) * ε := by
    have him : i ≠ m.val := fun h => (by decide : (0 : Fin 3) ≠ 1) (hi.symm.trans (h ▸ m.property))
    have hmj : m.val ≠ j := fun h => (by decide : (1 : Fin 3) ≠ 2) (m.property.symm.trans (h ▸ hj))
    have h₁ := heL _ _ him hi m.property a
    have h₂ := hUnitR _ _ hmj m.property hj
    have h := move_commutator U (root i m.val him a) (root m.val j hmj (1 : A)) v
    rw [root_chain him hmj hij (by simp [hi,m.property]) (by simp [m.property,hj]), mul_one] at h
    linarith only [h,h₁,h₂]
  obtain ⟨d,hd,x,hx,y,hy,z,hz,rfl⟩ := triangular_factors color m.val m.property g hg
  have hD := hDiag d hd
  have hX := rectangle_move_linear color U 0 1 (by decide) v (L*ε) heL x hx
  have hY := rectangle_move_linear color U 1 2 (by decide) v (L*ε) heR y hy
  have hZ := rectangle_move_linear color U 0 2 (by decide) v ((2*L+2)*ε) heC z hz
  change ‖U y v - v‖ ≤
    (Fintype.card (Row color 1) : ℝ) * (Fintype.card (Row color 2) : ℝ) * (L * ε) at hY
  change ‖U z v - v‖ ≤
    (Fintype.card (Row color 0) : ℝ) * (Fintype.card (Row color 2) : ℝ) * ((2 * L + 2) * ε) at hZ
  rw [hLast, Nat.cast_one, mul_one] at hY hZ
  calc
    _ ≤ ‖U d v - v‖ + ((‖U x v - v‖ + ‖U y v - v‖) + ‖U z v - v‖) :=
      (HaltingLCS.SpectralRoots.AbstractEJRectangleGap.move_mul U d (x*y*z) v).trans
      (add_le_add_right ((HaltingLCS.SpectralRoots.AbstractEJRectangleGap.move_mul U (x*y) z v).trans
        (add_le_add_left (HaltingLCS.SpectralRoots.AbstractEJRectangleGap.move_mul U x y v) _)) _)
    _ ≤ _ := add_le_add hD (add_le_add (add_le_add hX hY) hZ)
    _ = _ := by dsimp [budget,L]; ring


end

end HaltingLCS.AuxiliaryGap.Parabolic
