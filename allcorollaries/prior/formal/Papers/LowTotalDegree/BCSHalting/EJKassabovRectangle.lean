module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovTwoSlots
public import Papers.LowTotalDegree.BCSHalting.EJKassabovRootEmbedding
public import Papers.LowTotalDegree.BCSHalting.EJKassabovMatrixRankLifts
import Mathlib.Tactic

/-! The vertical two-slot restriction and its exact rank lifts. This is the
rectangular relative movement theorem when there are at least two rows. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovRectangle

open EJKassabovTwoSlots EJKassabovMatrixRankLifts EJKassabovCutoffLimit
open EJKassabovRootEmbedding EJKassabovRankShears EJKassabovPrefixLayers
open EJKassabovRectangularAction EJKassabovFullSlotShears
open EJKazhdanScalars CorrectedCodeMatrixAction HilbertSubgroupProjection

variable {X : Type} [Fintype X] [Nonempty X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem fixed_single_iff {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {A : Type} [Ring A]
    (U : elementary (I ⊕ J) A →* H ≃ₗᵢ[ℝ] H) (w : H) :
    w ∈ fixed U (upperMap (I := I) (J := J) (A := A)).range ↔
      ∀ i : I, ∀ j : J, ∀ a : A, U (upper (Matrix.single i j a)) w = w := by
  constructor
  · intro h i j a
    exact h _ ⟨Multiplicative.ofAdd (Matrix.single i j a), rfl⟩
  · intro h g hg
    obtain ⟨B, rfl⟩ := hg
    change U (upper B.toAdd) w = w
    rw [Matrix.matrix_eq_sum_single B.toAdd]
    apply upper_sum_fixed U w
    intro i _
    exact upper_sum_fixed U w _ _ (fun j _ => h i j (B.toAdd i j))

omit [Fintype X] [Nonempty X] [CompleteSpace H] in
theorem tests_restrict {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : I ↪ J) (U : elementary J (RingA X) →* H ≃ₗᵢ[ℝ] H)
    (v : H) (δ : ℝ) (hTest : Tests U v δ) :
    Tests (U.comp (embedElem e)) v δ := by
  intro i j hij
  constructor
  · simpa only [MonoidHom.comp_apply, embedElem_root] using
      (hTest (e i) (e j) (e.injective.ne hij)).1
  · intro x
    simpa only [MonoidHom.comp_apply, embedElem_root] using
      (hTest (e i) (e j) (e.injective.ne hij)).2 x

variable {p q : ℕ}

def firstTwo (hp : 2 ≤ p) : Fin 2 ↪ Fin p := ⟨fun i => i.castLE hp, fun _ _ h =>
  Fin.ext (congrArg (fun k : Fin p => k.val) h)⟩

def verticalIndices (hp : 2 ≤ p) (j : Fin q) :
    (Fin 2 ⊕ Unit) ↪ (Fin p ⊕ Fin q) :=
  (firstTwo hp).sumMap ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩

omit [Fintype X] [Nonempty X] [CompleteSpace H] in
theorem vertical_prefix_eq (hp : 2 ≤ p) (j : Fin q)
    (U : EL (Fin p) (Fin q) X →* H ≃ₗᵢ[ℝ] H) :
    fixed (U.comp (embedElem (verticalIndices hp j))) allTranslations =
      slotPrefix (slotFixed U (rowInColumnLetter j)) 2 := by
  ext w
  rw [prefix_mem]
  change w ∈ fixed (U.comp (embedElem (verticalIndices hp j)))
    (upperMap (I := Fin 2) (J := Unit) (A := RingA X)).range ↔ _
  rw [fixed_single_iff]
  have hroot (i : Fin 2) (k : Unit) (a : RingA X) :
      embedElem (verticalIndices hp j) (upper (Matrix.single i k a)) =
        rowInColumnLetter j (firstTwo hp i) a := by
    unfold rowInColumnLetter
    rw [upper_single, upper_single, embedElem_root]
    rfl
  simp only [MonoidHom.comp_apply, hroot]
  constructor
  · intro h i hi
    let k : Fin 2 := ⟨i.val, hi⟩
    have hk : firstTwo hp k = i := Fin.ext rfl
    apply (fixed_closure U _ w).2
    rintro _ ⟨a, rfl⟩
    exact hk ▸ h k () a
  · intro h k _ a
    exact (fixed_closure U _ w).1 (h (firstTwo hp k) k.isLt) _ ⟨a, rfl⟩

omit [CompleteSpace H] in
theorem orthogonal_projection_eq {M N : Submodule ℝ H}
    [Mᗮ.HasOrthogonalProjection] [Nᗮ.HasOrthogonalProjection] (h : M = N) (v : H) :
    Mᗮ.starProjection v = Nᗮ.starProjection v := by
  subst N
  rfl

theorem vertical_rank_base (hX : Fintype.card X = 3) (hp : 2 ≤ p) (j : Fin q)
    (U : EL (Fin p) (Fin q) X →* H ≃ₗᵢ[ℝ] H) (v : H) (δ : ℝ)
    (hδ : 0 ≤ δ) (hTest : Tests U v δ) :
    ‖(slotPrefix (slotFixed U (rowInColumnLetter j)) 2)ᗮ.starProjection v‖ ≤ 16 * δ := by
  let U₀ := U.comp (embedElem (verticalIndices hp j))
  have he : slotPrefix (slotFixed U (rowInColumnLetter j)) 2 = fixed U₀ allTranslations :=
    (vertical_prefix_eq hp j U).symm
  rw [orthogonal_projection_eq he v]
  exact vertical hX U₀ v δ hδ (tests_restrict _ U v δ hTest)

theorem rectangle_of_two_rows (hX : Fintype.card X = 3) (hp : 2 ≤ p) (hq : 0 < q)
    (U : EL (Fin p) (Fin q) X →* H ≃ₗᵢ[ℝ] H) (v : H) (δ : ℝ)
    (hδ : 0 ≤ δ) (hTest : Tests U v δ) (B : Matrix (Fin p) (Fin q) (RingA X)) :
    ‖U (upper B) v - v‖ ≤ relativeFactor (p + q) * δ := by
  apply rectangular_move_of_two_slots (by omega) hq (by omega) U v δ hδ
  · intro _
    exact vertical_rank_base hX hp ⟨0, hq⟩ U v δ hδ hTest
  · intro he
    omega
  · intro i j hij
    exact (hTest (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij)).1
  · intro i j hij
    exact (hTest (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij)).1

end Papers.LowTotalDegree.BCSHalting.EJKassabovRectangle
