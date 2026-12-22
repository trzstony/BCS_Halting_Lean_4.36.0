import ColumnStabilizerMovement

/-! Exact §6.2 three-block group and quantitative movement on its
original Hilbert representation. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.ThreeBlockMovement

open AbstractEJRootBlocks RootSystem ColumnStabilizerMovement
open Papers.LowTotalDegree.BCSHalting
open HilbertSubgroupProjection Finset
open scoped BigOperators Pointwise

variable {I A G : Type} [Group G] [Ring A] [CharP A 2] [RootSystem I A G]
variable (color : I → Fin 3)

def triangular : Subgroup G :=
  block (A := A) color 1 1 ⊔ (block (A := A) color 0 1 ⊔ block (A := A) color 1 2)

/-- A same-color diagonal block normalizes every rectangular block.
When a root conjugates a neighboring rectangular root, the possible
commutator has exactly the same rectangular pair of colors. -/
theorem diagonal_normalizes_block (d b c : Fin 3) (hbc : b ≠ c) :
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
        rw [root_chain k l j hkl hij hkj]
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
          rw [root_chain i k l hij hkl hil]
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

theorem first_diagonal_normalizes_triangular :
    block (G := G) (A := A) color 0 0 ≤ Subgroup.normalizer (triangular (A := A) color : Set G) := by
  unfold triangular
  apply le_trans _ (Subgroup.inf_normalizer_le_normalizer_sup _ _)
  apply le_inf
  · exact block_normalizes_of_separated color (by decide : (0 : Fin 3) ≠ 1) (by decide)
  · apply le_trans _ (Subgroup.inf_normalizer_le_normalizer_sup _ _)
    exact le_inf (diagonal_normalizes_block color 0 0 1 (by decide))
      (diagonal_normalizes_block color 0 1 2 (by decide))

omit [CharP A 2] in
theorem triangular_eq_all_three (j : I) (hj : color j = 1) :
    triangular (A := A) color =
      block (A := A) color 1 1 ⊔
        (block (A := A) color 0 1 ⊔ block (A := A) color 1 2 ⊔ block (A := A) color 0 2) := by
  unfold triangular
  rw [sup_eq_left.mpr (block_center_le_vertex (A := A) color (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (1 : Fin 3) ≠ 2) j hj)]

omit [CharP A 2] in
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
    (le_inf (diagonal_normalizes_block color 1 0 1 (by decide))
      (diagonal_normalizes_block color 1 1 2 (by decide))).trans
      (Subgroup.inf_normalizer_le_normalizer_sup X Y)
  change g ∈ ((Q ⊔ (X ⊔ Y) : Subgroup G) : Set G) at hg
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hd] at hg
  obtain ⟨d,hd,w,hw,rfl⟩ := hg
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ :=
    AbstractEJRectangleGap.vertex_factors color (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2) j hj w hw
  exact ⟨d,hd,x,hx,y,hy,z,hz,rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)
variable [Fintype I]

omit [CharP A 2] in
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
    rw [root_chain i l.val j hil hlj hij, one_mul] at h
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
    rw [root_chain i l.val j hil hlj hij, mul_one] at h
    dsimp only [L, Lq]
    linarith only [h,h₁,h₂]
  have heC (i j : I) (hij : i ≠ j) (hi : color i = 0) (hj : color j = 2) (a : A) :
      ‖U (root i j hij a) v - v‖ ≤ (2 * L + 2) * ε := by
    have him : i ≠ m.val := fun h => (by decide : (0 : Fin 3) ≠ 1) (hi.symm.trans (h ▸ m.property))
    have hmj : m.val ≠ j := fun h => (by decide : (1 : Fin 3) ≠ 2) (m.property.symm.trans (h ▸ hj))
    have h₁ := heL _ _ him hi m.property a
    have h₂ := hUnitR _ _ hmj m.property hj
    have h := move_commutator U (root i m.val him a) (root m.val j hmj (1 : A)) v
    rw [root_chain i m.val j him hmj hij, mul_one] at h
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
      (AbstractEJRectangleGap.move_mul U d (x*y*z) v).trans
      (add_le_add_right ((AbstractEJRectangleGap.move_mul U (x*y) z v).trans
        (add_le_add_left (AbstractEJRectangleGap.move_mul U x y v) _)) _)
    _ ≤ _ := add_le_add hD (add_le_add (add_le_add hX hY) hZ)
    _ = _ := by dsimp [budget,L]; ring

omit [CharP A 2] [Fintype I] in
theorem diagonal_eq_middle :
    (AbstractColumnStabilizer.diagonal (A := A) {i | color i ≠ 1} : Subgroup G) =
      block (A := A) color 1 1 := by
  unfold AbstractColumnStabilizer.diagonal block blockRoots
  congr 1
  ext g
  constructor
  · rintro ⟨i,j,hij,hi,hj,a,rfl⟩
    exact ⟨i,j,hij,a,not_not.mp hi,not_not.mp hj,rfl⟩
  · rintro ⟨i,j,hij,a,hi,hj,rfl⟩
    exact ⟨i,j,hij,not_not.mpr hi,not_not.mpr hj,a,rfl⟩

end HaltingLCS.SpectralRoots.ThreeBlockMovement
