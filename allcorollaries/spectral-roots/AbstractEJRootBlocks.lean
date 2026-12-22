import Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle
import SteinbergRoots
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! The actual block root subgroups in EJ §6.1, defined inside the
the generated Steinberg-root image, with the class-two angle. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.AbstractEJRootBlocks

open Papers.LowTotalDegree.BCSHalting
open RootSystem

open EJClassTwoAngle HilbertSubgroupProjection

variable {I A K G : Type} [Group G] [Ring A] [RootSystem I A G]
variable (color : I → K)

def blockRoots (b c : K) : Set G :=
  {g | ∃ (i j : I) (hij : i ≠ j) (a : A), color i = b ∧ color j = c ∧
    g = root i j hij a}

def block (b c : K) : Subgroup G := Subgroup.closure (blockRoots (A := A) color b c)

theorem root_mem_block {b c : K} {i j : I} (hij : i ≠ j)
    (hi : color i = b) (hj : color j = c) (a : A) :
    root i j hij a ∈ block (A := A) color b c :=
  Subgroup.subset_closure ⟨i, j, hij, a, hi, hj, rfl⟩

theorem block_commute {b c e f : K} (hce : c ≠ e) (hfb : f ≠ b)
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

theorem commutator_root_chain {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : A) :
    EJClassTwoAngle.commutator (root i j hij a) (root j k hjk b) = root i k hik (a * b) := by
  exact root_chain i j k hij hjk hik a b

/-- Cross-block root groups generate the generated root image.
The missing within-block roots are recovered via one pivot in a
second block. -/
theorem blocks_generate [Nontrivial K] (hcolor : Function.Surjective color) :
    (⨆ (b : K) (c : K) (_ : b ≠ c), block (G := G) (A := A) color b c) = ⊤ := by
  let S := ⨆ (b : K) (c : K) (_ : b ≠ c), block (G := G) (A := A) color b c
  have hM {b c} (hbc : b ≠ c) : block (G := G) (A := A) color b c ≤ S :=
    le_iSup_of_le b (le_iSup_of_le c (le_iSup (fun _ : b ≠ c => block (G := G) (A := A) color b c) hbc))
  apply top_unique
  intro g _
  have hG : ∀ (i j : I) (hij : i ≠ j) (a : A), root i j hij a ∈ S := by
    intro i j hij a
    by_cases h : color i = color j
    · obtain ⟨c, hc⟩ := exists_ne (color i)
      obtain ⟨k, hk⟩ := hcolor c
      have hik : i ≠ k := fun e => hc ((e ▸ hk).symm)
      have hkj : k ≠ j := fun e => hc ((e ▸ hk).symm.trans h.symm)
      have h1 := hM hc.symm (root_mem_block (A := A) color hik rfl hk a)
      have h2 := hM (hc.trans_eq h) (root_mem_block (A := A) color hkj hk rfl (1 : A))
      have h3 : EJClassTwoAngle.commutator (root i k hik a) (root k j hkj (1 : A)) ∈ S :=
        S.mul_mem (S.mul_mem (S.mul_mem h1 h2) (S.inv_mem h1)) (S.inv_mem h2)
      rwa [commutator_root_chain hik hkj hij, mul_one] at h3
    · exact hM h (root_mem_block (A := A) color hij rfl rfl a)
  have hle : Subgroup.closure
      {u : G | ∃ (i j : I) (hij : i ≠ j) (a : A), u = root i j hij a} ≤ S :=
    (Subgroup.closure_le _).2 (by
      rintro _ ⟨i, j, hij, a, rfl⟩
      exact hG i j hij a)
  rw [RootSystem.generates (I := I) (A := A)] at hle
  exact hle (show g ∈ (⊤ : Subgroup G) from trivial)

/-- The third block is forced by first and second blocks and a single
coordinate in the middle block. -/
theorem block_center_le_vertex
    {b c e : K} (hbc : b ≠ c) (hce : c ≠ e) (j : I) (hj : color j = c) :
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
  rw [← mul_one a, ← commutator_root_chain hij hjk hik]
  exact V.mul_mem (V.mul_mem (V.mul_mem h1 h2) (V.inv_mem h1)) (V.inv_mem h2)

theorem block_normalizes_of_separated {b c e f : K} (hce : c ≠ e) (hfb : f ≠ b) :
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
    {b c e : K} (hbc : b ≠ c) (_hce : c ≠ e) (hbe : b ≠ e) :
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
        have he := commutator_root_chain hij hkl hli.symm a s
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

/-- The second edge block also normalizes the subgroup generated by
the first edge block and the central block. -/
theorem block_normalizes_neighbor_center_reverse [CharP A 2]
    {b c e : K} (_hbc : b ≠ c) (hce : c ≠ e) (hbe : b ≠ e) :
    block (G := G) (A := A) color c e ≤
      Subgroup.normalizer ((block (G := G) (A := A) color b c ⊔ block (A := A) color b e : Subgroup _) : Set _) := by
  let X := block (G := G) (A := A) color b c
  let Z := block (G := G) (A := A) color b e
  let N := X ⊔ Z
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, k, hjk, a, hj, hk, rfl⟩
  let g := root j k hjk a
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
      rintro _ ⟨i, l, hil, s, hi, hl, rfl⟩
      change g * root i l hil s * g⁻¹ ∈ N
      have hu : root i l hil s ∈ N :=
        (le_sup_left : X ≤ N) (root_mem_block (A := A) color hil hi hl s)
      have hik : i ≠ k := fun h => hbe (hi.symm.trans (h ▸ hk))
      by_cases hlj : l = j
      · subst l
        have h1 : root i k hik (s * a) ∈ N :=
          (le_sup_right : Z ≤ N) (root_mem_block (A := A) color hik hi hk _)
        have he := commutator_root_chain hil hjk hik s a
        change EJClassTwoAngle.commutator (root i j hil s) g = _ at he
        have hf : g * root i j hil s * g⁻¹ =
            (EJClassTwoAngle.commutator (root i j hil s) g)⁻¹ * root i j hil s := by
          unfold EJClassTwoAngle.commutator
          group
        rw [hf, he]
        exact N.mul_mem (N.inv_mem h1) hu
      · have he := root_commute j k i l hjk hil hik.symm hlj a s
        change g * root i l hil s = root i l hil s * g at he
        rw [he, mul_assoc, mul_inv_cancel, mul_one]
        exact hu
    · intro u hu
      have hgZ : g ∈ Subgroup.normalizer (Z : Set _) :=
        block_normalizes_of_separated (A := A) color hbe.symm hce.symm
          (root_mem_block (A := A) color hjk hj hk a)
      exact (le_sup_right : Z ≤ N) ((Subgroup.mem_normalizer_iff.mp hgZ u).1 hu)
  rw [Subgroup.mem_normalizer_iff]
  intro u
  refine ⟨gfwd u, fun h => ?_⟩
  have he : g * (g * u * g⁻¹) * g⁻¹ = u := by
    calc
      _ = (g * g) * u * (g * g)⁻¹ := by group
      _ = u := by rw [g2, inv_one, one_mul, mul_one]
  simpa only [he] using gfwd _ h

section Angle

variable [CharP A 2]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

/-- Characteristic-two form of the A₂ vertex angle. The shared block is
generated by standard commutators with just one pivot in the middle
part. This holds for infinite Hilbert spaces and genuinely arbitrary
rectangular block sizes. -/
theorem vertex_projection_bound
    {b c e : K} (hbc : b ≠ c) (hce : c ≠ e) (hbe : b ≠ e)
    (j : I) (hj : color j = c)
    (v : H) (hv : v ∈ fixed U (block (A := A) color b c))
    (hzv : v ∈ (fixed U (block (A := A) color b e))ᗮ) :
    2 * ‖expectation U (block (A := A) color c e) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let L := {i : I // color i = b}
  let R := {i : I // color i = e}
  let X := block (G := G) (A := A) color b c
  let Y := block (G := G) (A := A) color c e
  let Z := block (G := G) (A := A) color b e
  have hi (i : L) : i.val ≠ j := fun h => hbc (i.property.symm.trans (h ▸ hj))
  have hk (k : R) : j ≠ k.val := fun h => hce (hj.symm.trans (h ▸ k.property))
  have hik (i : L) (k : R) : i.val ≠ k.val :=
    fun h => hbe (i.property.symm.trans (h ▸ k.property))
  let x (p : L × R × A) : X :=
    ⟨root p.1.val j (hi p.1) p.2.2, root_mem_block (A := A) color _ p.1.property hj _⟩
  let y (p : L × R × A) : Y :=
    ⟨root j p.2.1.val (hk p.2.1) (1 : A), root_mem_block (A := A) color _ hj p.2.1.property _⟩
  let z (p : L × R × A) := EJClassTwoAngle.commutator (x p : G) (y p : G)
  have he (p) : z p = root p.1.val p.2.1.val (hik p.1 p.2.1) p.2.2 := by
    dsimp [z, x, y]
    rw [commutator_root_chain, mul_one]
  have hZ (p) : z p ∈ Z := by
    rw [he]
    exact root_mem_block (A := A) color _ p.1.property p.2.1.property _
  have hClosure : Subgroup.closure (Set.range z) = Z := by
    apply le_antisymm
    · exact (Subgroup.closure_le _).mpr (by rintro _ ⟨p, rfl⟩; exact hZ p)
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, k, h, a, hib, hke, rfl⟩
      apply Subgroup.subset_closure
      exact ⟨(⟨i, hib⟩, ⟨k, hke⟩, a), he _⟩
  apply norm_proj_sq_of_central_commutators U X Y x y
  · exact fun i g hg => block_commute (A := A) color hbe.symm hbc.symm _ (hZ i) _ hg
  · exact fun i g hg => block_commute (A := A) color hce.symm hbe.symm _ (hZ i) _ hg
  · exact fun i k => block_commute (A := A) color hbe.symm hbe.symm _ (hZ i) _ (hZ k)
  · intro p
    change z p * z p = 1
    rw [he, ← root_add, CharTwo.add_self_eq_zero, root_zero]
  · exact hv
  · change v ∈ (fixed U (Subgroup.closure (Set.range z)))ᗮ
    rwa [hClosure]

end Angle

end HaltingLCS.SpectralRoots.AbstractEJRootBlocks
