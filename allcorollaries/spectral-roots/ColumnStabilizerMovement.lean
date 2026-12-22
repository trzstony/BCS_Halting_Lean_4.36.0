import AbstractColumnStabilizer
import AbstractRectanglePacking
import SteinbergSpectralEndpoints
import Papers.LowTotalDegree.BCSHalting.BoundedOrbit

/-! Quantitative movement and invariant-space distance for a coordinate
column stabilizer, in an arbitrary exact Steinberg-root image. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.ColumnStabilizerMovement

open AbstractColumnStabilizer AbstractEJRootBlocks RootSystem
open Papers.LowTotalDegree.BCSHalting
open HilbertSubgroupProjection Finset
open scoped BigOperators Pointwise Function

variable {I A G : Type} [Group G] [Ring A] [RootSystem I A G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

def Aq (q : ℕ) : ℝ := 288 * q

def Lq (q : ℕ) : ℝ := 2 + 2 * Aq q

theorem move_inv (x : G) (v : H) : ‖U x⁻¹ v - v‖ = ‖U x v - v‖ := by
  calc
    _ = ‖U x (U x⁻¹ v - v)‖ := ((U x).norm_map _).symm
    _ = ‖v - U x v‖ := by rw [map_sub, ← act_mul, mul_inv_cancel, map_one]; rfl
    _ = _ := norm_sub_rev _ _

theorem move_commutator (x y : G) (v : H) :
    ‖U (EJClassTwoAngle.commutator x y) v - v‖ ≤ 2 * ‖U x v - v‖ + 2 * ‖U y v - v‖ := by
  unfold EJClassTwoAngle.commutator
  have h₁ := AbstractEJRectangleGap.move_mul U (x * y * x⁻¹) y⁻¹ v
  have h₂ := AbstractEJRectangleGap.move_mul U (x * y) x⁻¹ v
  have h₃ := AbstractEJRectangleGap.move_mul U x y v
  rw [move_inv] at h₁ h₂
  linarith only [h₁, h₂, h₃]

theorem move_noncommProd {T : Type*} [DecidableEq T] (s : Finset T) (f : T → G)
    (hc : (s : Set T).Pairwise (Commute on f)) (v : H) :
    ‖U (s.noncommProd f hc) v - v‖ ≤ ∑ i ∈ s, ‖U (f i) v - v‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, sum_insert hi]
    have hcs : (s : Set T).Pairwise (Commute on f) :=
      fun a ha b hb hab => hc (mem_insert_of_mem ha) (mem_insert_of_mem hb) hab
    exact (AbstractEJRectangleGap.move_mul U (f i) (s.noncommProd f hcs) v).trans
      (add_le_add_right (ih hcs) _)

open Classical in
/-- Encode an arbitrary row subset and its complement as two colors. -/
def coloring (D : Set I) (i : I) : Bool := if i ∈ D then true else false

@[simp] theorem coloring_eq_true (D : Set I) (i : I) : coloring D i = true ↔ i ∈ D := by
  classical
  by_cases h : i ∈ D <;> simp [coloring, h]

@[simp] theorem coloring_eq_false (D : Set I) (i : I) : coloring D i = false ↔ i ∉ D := by
  classical
  by_cases h : i ∈ D <;> simp [coloring, h]

theorem upper_eq_block (D : Set I) :
    (upper (A := A) D : Subgroup G) = block (A := A) (coloring D) true false := by
  unfold upper block
  congr 1
  ext g
  constructor
  · rintro ⟨i, j, hij, hi, hj, a, rfl⟩
    exact ⟨i,j,hij,a,(coloring_eq_true D i).2 hi,(coloring_eq_false D j).2 hj,rfl⟩
  · rintro ⟨i, j, hij, a, hi, hj, rfl⟩
    exact ⟨i,j,hij,(coloring_eq_true D i).1 hi,(coloring_eq_false D j).1 hj,a,rfl⟩

/-- Complement indices and their exact root inside the generated
diagonal block, without an injectivity claim. -/
abbrev Complement (D : Set I) := {i : I // i ∉ D}

def diagonalRoot (D : Set I) (i j : Complement D) (hij : i ≠ j) (a : A) :
    (diagonal (A := A) D : Subgroup G) :=
  ⟨root i.val j.val (fun h => hij (Subtype.ext h)) a,
    Subgroup.subset_closure ⟨i.val, j.val, _, i.property, j.property, a, rfl⟩⟩

@[instance_reducible] def diagonalRootSystem (D : Set I) :
    RootSystem (Complement D) A (diagonal (A := A) D : Subgroup G) where
  root := diagonalRoot D
  root_zero i j hij := by
    apply Subtype.ext
    exact root_zero i.val j.val _
  root_add i j hij a b := by
    apply Subtype.ext
    exact root_add i.val j.val _ a b
  root_commute i j k l hij hkl hjk hli a b := by
    apply Subtype.ext
    exact (root_commute i.val j.val k.val l.val _ _
      (fun h => hjk (Subtype.ext h)) (fun h => hli (Subtype.ext h)) a b).eq
  root_chain i j k hij hjk hik a b := by
    apply Subtype.ext
    exact root_chain i.val j.val k.val _ _ _ a b
  generates := by
    apply top_unique
    rintro ⟨g,hg⟩ _
    change g ∈ Subgroup.closure _ at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,j,hij,hi,hj,a,rfl⟩ := hx
      exact Subgroup.subset_closure ⟨⟨i,hi⟩,⟨j,hj⟩,fun h => hij (congrArg Subtype.val h),a,rfl⟩
    | one => exact Subgroup.one_mem _
    | mul x y _ _ hx hy => exact Subgroup.mul_mem _ (hx (Subgroup.mem_top _)) (hy (Subgroup.mem_top _))
    | inv x _ hx => exact Subgroup.inv_mem _ (hx (Subgroup.mem_top _))

variable [Fintype I]

open Classical in
theorem positions_card (D : Set I) :
    Fintype.card (Positions (coloring D) true false) =
      Fintype.card {i : I // i ∈ D} * Fintype.card {j : I // j ∉ D} := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (Equiv.prodCongr
    (Equiv.subtypeEquivRight fun i => coloring_eq_true D i)
    (Equiv.subtypeEquivRight fun i => coloring_eq_false D i))

open Classical in
theorem upper_move (D : Set I) (v : H) (M : ℝ)
    (hEntry : ∀ i j : I, ∀ hij : i ≠ j, i ∈ D → j ∉ D → ∀ a : A,
      ‖U (root i j hij a) v - v‖ ≤ M)
    (x : G) (hx : x ∈ upper (A := A) D) :
    ‖U x v - v‖ ≤ (Fintype.card {i : I // i ∈ D} : ℝ) *
      (Fintype.card {j : I // j ∉ D} : ℝ) * M := by
  classical
  rw [upper_eq_block] at hx
  obtain ⟨a, rfl⟩ := block_exists_pack (coloring D) (by decide : true ≠ false) x hx
  unfold pack
  refine (move_noncommProd U _ _ _ v).trans ?_
  have ht (p : Positions (coloring D) true false) :
      ‖U (entry (coloring D) (by decide : true ≠ false) p (a p)) v - v‖ ≤ M :=
    hEntry p.1.val p.2.val _ ((coloring_eq_true D p.1.val).1 p.1.property)
      ((coloring_eq_false D p.2.val).1 p.2.property) (a p)
  refine (sum_le_sum (fun p _ => ht p)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc (f : Fintype (Positions (coloring D) true false)) :
      (@Finset.univ _ f).card = Fintype.card {i : I // i ∈ D} * Fintype.card {j : I // j ∉ D} := by
    rw [@Finset.card_univ _ f, ← Fintype.card_prod]
    exact Fintype.card_congr (Equiv.prodCongr
      (Equiv.subtypeEquivRight fun i => coloring_eq_true D i)
      (Equiv.subtypeEquivRight fun i => coloring_eq_false D i))
  rw [hc, Nat.cast_mul]

open Classical in
theorem upper_root_move (D : Set I) (hq : 3 ≤ Fintype.card {j : I // j ∉ D})
    (v : H) (ε : ℝ)
    (hUnit : ∀ i j : I, ∀ hij : i ≠ j, i ∈ D → j ∉ D →
      ‖U (root i j hij (1 : A)) v - v‖ ≤ ε)
    (hDiag : ∀ x ∈ diagonal (A := A) D, ‖U x v - v‖ ≤ Aq (Fintype.card {j : I // j ∉ D}) * ε)
    (i j : I) (hij : i ≠ j) (hi : i ∈ D) (hj : j ∉ D) (a : A) :
    ‖U (root i j hij a) v - v‖ ≤ Lq (Fintype.card {j : I // j ∉ D}) * ε := by
  have hc : 1 < Fintype.card {j : I // j ∉ D} := by omega
  let _ : Nontrivial {j : I // j ∉ D} := Fintype.one_lt_card_iff_nontrivial.1 hc
  obtain ⟨l, hl⟩ := exists_ne (⟨j, hj⟩ : {j : I // j ∉ D})
  have hlj : l.val ≠ j := fun h => hl (Subtype.ext h)
  have hil : i ≠ l.val := fun h => l.property (h ▸ hi)
  have hm₁ := hUnit i l.val hil hi l.property
  have hm₂ := hDiag (root l.val j hlj a)
    (Subgroup.subset_closure ⟨l.val, j, hlj, l.property, hj, a, rfl⟩)
  have hm := move_commutator U (root i l.val hil (1 : A)) (root l.val j hlj a) v
  rw [root_chain i l.val j hil hlj hij, one_mul] at hm
  unfold Lq
  linarith only [hm, hm₁, hm₂]

open Classical in
/-- One complementary diagonal factor and one upper rectangle give
the literal coordinate stabilizer movement budget in §6.2. -/
theorem outside_move (D : Set I) (hq : 3 ≤ Fintype.card {j : I // j ∉ D})
    (v : H) (ε : ℝ)
    (hUnit : ∀ i j : I, ∀ hij : i ≠ j, i ∈ D → j ∉ D →
      ‖U (root i j hij (1 : A)) v - v‖ ≤ ε)
    (hDiag : ∀ x ∈ diagonal (A := A) D, ‖U x v - v‖ ≤ Aq (Fintype.card {j : I // j ∉ D}) * ε)
    (g : G) (hg : g ∈ outside (A := A) D) :
    ‖U g v - v‖ ≤
      (Aq (Fintype.card {j : I // j ∉ D}) +
        (Fintype.card {i : I // i ∈ D} : ℝ) * (Fintype.card {j : I // j ∉ D} : ℝ) *
          Lq (Fintype.card {j : I // j ∉ D})) * ε := by
  classical
  change g ∈ ((outside (A := A) D : Subgroup G) : Set G) at hg
  rw [outside_eq_sup, Subgroup.coe_mul_of_left_le_normalizer_right _ _
    (diagonal_le_normalizer_upper D)] at hg
  obtain ⟨x, hx, y, hy, rfl⟩ := hg
  have hb := upper_move U D v (Lq (Fintype.card {j : I // j ∉ D}) * ε)
    (upper_root_move U D hq v ε hUnit hDiag) y hy
  calc
    _ ≤ ‖U x v - v‖ + ‖U y v - v‖ := AbstractEJRectangleGap.move_mul U x y v
    _ ≤ _ := add_le_add (hDiag x hx) hb
    _ = _ := by ring

open Set in
private theorem fixed_near_poly [CompleteSpace H] (U : G →* (H ≃ₗᵢ[ℝ] H)) (v : H) (R : ℝ)
    (hbound : ∀ g, ‖U g v - v‖ ≤ R) :
    ∃ w : H, (∀ g, U g w = w) ∧ ‖v - w‖ ≤ R := by
  let S := range (fun g : G => U g v)
  let C := closure (convexHull ℝ S)
  have hconv : Convex ℝ C := (convex_convexHull ℝ S).closure
  have hS : S ⊆ C := (subset_convexHull ℝ S).trans subset_closure
  have hball : C ⊆ Metric.closedBall v R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall v R)
    rintro _ ⟨g,rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hbound g
  have hstable (g : G) : MapsTo (U g) C C := by
    have hpre : Convex ℝ ((U g) ⁻¹' C) :=
      hconv.is_linear_preimage (U g).toLinearEquiv.toLinearMap.isLinear
    have hSpre : S ⊆ (U g) ⁻¹' C := by
      rintro _ ⟨a,rfl⟩
      change U g (U a v) ∈ C
      rw [← show U (g * a) v = U g (U a v) by rw [map_mul]; rfl]
      exact hS (mem_range_self (g * a))
    exact closure_minimal (convexHull_min hSpre hpre)
      (isClosed_closure.preimage (U g).continuous)
  obtain ⟨w, hw, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (show C.Nonempty from ⟨_, hS (mem_range_self (1 : G))⟩)
    (show IsComplete C from isClosed_closure.isComplete) hconv (0 : H)
  refine ⟨w, ?_, ?_⟩
  · intro g
    have hnorm : ‖U g w‖ = ‖w‖ := (U g).norm_map w
    have hUg := hstable g hw
    have hmid : (1/2 : ℝ) • (w + U g w) ∈ C := by
      rw [smul_add]
      exact hconv hw hUg (by norm_num) (by norm_num) (by norm_num)
    have hle : ‖w‖ ≤ ‖(1/2 : ℝ) • (w + U g w)‖ := by
      have hh := ciInf_le (show BddBelow (range (fun y : C => ‖(0 : H) - (y : H)‖)) from
        ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩)
        (⟨_, hmid⟩ : C)
      rw [← hmin] at hh
      simpa only [zero_sub, norm_neg] using hh
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))] at hle
    apply (eq_of_norm_eq_of_norm_add_eq hnorm.symm ?_).symm
    rw [hnorm]
    linarith [norm_add_le w (U g w)]
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact hball hw


theorem fixed_distance_of_uniform_move [CompleteSpace H] (P : Subgroup G) (v : H) (B : ℝ)
    (hB : ∀ g ∈ P, ‖U g v - v‖ ≤ B) : ‖(fixed U P)ᗮ.starProjection v‖ ≤ B := by
  obtain ⟨w, hw, hb⟩ := fixed_near_poly (U.comp P.subtype) v B
    (fun g : P => hB g.val g.property)
  have hm : w ∈ fixed U P := fun g hg => hw ⟨g, hg⟩
  have hp : ‖v - (fixed U P).starProjection v‖ ≤ ‖v - w‖ := by
    simpa only [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist] using
      (Metric.infDist_le_dist_of_mem hm : Metric.infDist v (fixed U P : Set H) ≤ dist v w)
  rw [Submodule.starProjection_orthogonal_val]
  exact hp.trans hb

open Classical in
/-- The same budget, without doubling, bounds distance to the actual
column-stabilizer invariant subspace. -/
theorem outside_distance [CompleteSpace H] (D : Set I)
    (hq : 3 ≤ Fintype.card {j : I // j ∉ D}) (v : H) (ε : ℝ)
    (hUnit : ∀ i j : I, ∀ hij : i ≠ j, i ∈ D → j ∉ D →
      ‖U (root i j hij (1 : A)) v - v‖ ≤ ε)
    (hDiag : ∀ x ∈ diagonal (A := A) D, ‖U x v - v‖ ≤ Aq (Fintype.card {j : I // j ∉ D}) * ε) :
    ‖(fixed U (outside (A := A) D))ᗮ.starProjection v‖ ≤
      (Aq (Fintype.card {j : I // j ∉ D}) +
        (Fintype.card {i : I // i ∈ D} : ℝ) * (Fintype.card {j : I // j ∉ D} : ℝ) *
          Lq (Fintype.card {j : I // j ∉ D})) * ε := by
  let P : Subgroup G := outside (A := A) D
  let B := (Aq (Fintype.card {j : I // j ∉ D}) +
      (Fintype.card {i : I // i ∈ D} : ℝ) * (Fintype.card {j : I // j ∉ D} : ℝ) *
        Lq (Fintype.card {j : I // j ∉ D})) * ε
  obtain ⟨w, hw, hb⟩ := fixed_near_poly (U.comp P.subtype) v B
    (fun g : P => outside_move U D hq v ε hUnit hDiag g.val g.property)
  have hm : w ∈ fixed U P := fun g hg => hw ⟨g, hg⟩
  have hp : ‖v - (fixed U P).starProjection v‖ ≤ ‖v - w‖ := by
    simpa only [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist] using
      (Metric.infDist_le_dist_of_mem hm : Metric.infDist v (fixed U P : Set H) ≤ dist v w)
  rw [Submodule.starProjection_orthogonal_val]
  exact hp.trans hb

/-- Conversion of the uniform invariant-distance estimate into an
orbit estimate, on the same vector and the same representation. -/
theorem move_le_two_projection [CompleteSpace H] (P : Subgroup G) (v : H) (g : G) (hg : g ∈ P) :
    ‖U g v - v‖ ≤ 2 * ‖(fixed U P)ᗮ.starProjection v‖ := by
  let w := (fixed U P)ᗮ.starProjection v
  have he : U g w - w = U g v - v := by
    change U g ((fixed U P)ᗮ.starProjection v) - (fixed U P)ᗮ.starProjection v = _
    rw [Submodule.starProjection_orthogonal_val,map_sub]
    have hx : U g (expectation U P v) = expectation U P v :=
      (fixed U P).starProjection_apply_mem v g hg
    change U g v - U g (expectation U P v) - (v - expectation U P v) = _
    rw [hx, sub_sub_sub_cancel_right]
  rw [← he]
  calc
    _ ≤ ‖U g w‖ + ‖w‖ := norm_sub_le _ _
    _ = 2 * ‖w‖ := by rw [(U g).norm_map, two_mul]

open Classical in
theorem diagonal_move_from_entries [CharP A 2] [CompleteSpace H] (D : Set I)
    (hq : 3 ≤ Fintype.card (Complement D)) (v : H) (ε : ℝ) (hε : 0 ≤ ε)
    (hEntry : ∀ i j : I, ∀ hij : i ≠ j, i ∉ D → j ∉ D → ∀ a : A,
      ‖U (root i j hij a) v - v‖ ≤ 18 * ε)
    (g : G) (hg : g ∈ diagonal (A := A) D) :
    ‖U g v - v‖ ≤ Aq (Fintype.card (Complement D)) * ε := by
  classical
  let P : Subgroup G := diagonal (A := A) D
  let J := U.comp P.subtype
  let _ : RootSystem (Complement D) A P := diagonalRootSystem D
  have hD : ∀ i j : Complement D, ∀ hij : i ≠ j, ∀ a : A,
      ‖J (root i j hij a) v - v‖ ≤ 18 * ε :=
    fun i j hij a => hEntry i.val j.val _ i.property j.property a
  have h := steinberg_distance_from_18 J (threeColor (Complement D))
    (threeColor_surjective hq) v ε hε hD
  have hm := move_le_two_projection J ⊤ v (⟨g,hg⟩ : P) (Subgroup.mem_top _)
  change ‖U g v - v‖ ≤ _
  refine hm.trans ?_
  unfold Aq
  linarith only [h]

end HaltingLCS.SpectralRoots.ColumnStabilizerMovement
