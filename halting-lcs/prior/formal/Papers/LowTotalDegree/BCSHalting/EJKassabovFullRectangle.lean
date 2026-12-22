module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovRectangle
public import Papers.LowTotalDegree.BCSHalting.EJKassabovFlipFixed
import Mathlib.Tactic

/-! The horizontal two-slot case follows by the checked transpose/reversal.
Together with the vertical restriction and the rank lifts, this gives the
relative movement estimate for every nontrivial rectangular block in
total rank at least three. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovFullRectangle

open EJKassabovTwoSlots EJKassabovMatrixRankLifts EJKassabovCutoffLimit
open EJKassabovRootEmbedding EJKassabovRankShears EJKassabovPrefixLayers
open EJKassabovRectangularAction EJKassabovRectangle EJKassabovWordReversal
open EJKassabovTransposeEquiv EJKassabovFlipFixed EJKazhdanScalars
open CorrectedCodeMatrixAction HilbertSubgroupProjection

variable {X : Type} [Fintype X] [Nonempty X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem horizontal (hX : Fintype.card X = 3) (U : EL Unit (Fin 2) X →* H ≃ₗᵢ[ℝ] H)
    (v : H) (δ : ℝ) (hδ : 0 ≤ δ) (hTest : Tests U v δ) :
    ‖(fixed U allTranslations)ᗮ.starProjection v‖ ≤ 16 * δ := by
  rw [orthogonal_projection_eq (fixed_flip (I := Fin 2) (J := Unit) U).symm v]
  apply vertical hX _ v δ hδ
  intro i j hij
  constructor
  · simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, flip_root, reverseWord_one] using
      (hTest ((Equiv.sumComm (Fin 2) Unit) j) ((Equiv.sumComm (Fin 2) Unit) i)
        ((Equiv.sumComm (Fin 2) Unit).injective.ne hij.symm)).1
  · intro x
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, flip_root, reverseWord_ι] using
      (hTest ((Equiv.sumComm (Fin 2) Unit) j) ((Equiv.sumComm (Fin 2) Unit) i)
        ((Equiv.sumComm (Fin 2) Unit).injective.ne hij.symm)).2 x

variable {p q : ℕ}

def horizontalIndices (i : Fin p) (hq : 2 ≤ q) :
    (Unit ⊕ Fin 2) ↪ (Fin p ⊕ Fin q) :=
  (⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Fin p).sumMap (firstTwo hq)

omit [Fintype X] [Nonempty X] [CompleteSpace H] in
theorem horizontal_prefix_eq (hp : p = 1) (hq : 2 ≤ q)
    (U : EL (Fin p) (Fin q) X →* H ≃ₗᵢ[ℝ] H) :
    fixed (U.comp (embedElem (horizontalIndices ⟨0, by omega⟩ hq))) allTranslations =
      slotPrefix (slotFixed U wholeColLetter) 2 := by
  let i0 : Fin p := ⟨0, by omega⟩
  let e := horizontalIndices i0 hq
  ext w
  rw [prefix_mem]
  change w ∈ fixed (U.comp (embedElem e))
    (upperMap (I := Unit) (J := Fin 2) (A := RingA X)).range ↔ _
  rw [fixed_single_iff]
  have hroot (i : Unit) (j : Fin 2) (a : RingA X) :
      embedElem e (upper (Matrix.single i j a)) =
        rowInColumnLetter (firstTwo hq j) i0 a := by
    unfold rowInColumnLetter
    rw [upper_single, upper_single, embedElem_root]
    rfl
  simp only [MonoidHom.comp_apply, hroot]
  have hrow (i : Fin p) : i = i0 := Fin.ext (by have h := i.isLt; change i.val = 0; omega)
  constructor
  · intro h j hj
    let k : Fin 2 := ⟨j.val, hj⟩
    have hk : firstTwo hq k = j := Fin.ext rfl
    apply (constituent_column_fixed U w j).2
    intro i
    rw [hrow i, ← hk]
    apply (fixed_closure U _ w).2
    rintro _ ⟨a, rfl⟩
    exact h () k a
  · intro h _ j a
    have hh := (constituent_column_fixed U w (firstTwo hq j)).1
      (h (firstTwo hq j) j.isLt) i0
    exact (fixed_closure U _ w).1 hh _ ⟨a, rfl⟩

theorem horizontal_rank_base (hX : Fintype.card X = 3) (hp : p = 1) (hq : 2 ≤ q)
    (U : EL (Fin p) (Fin q) X →* H ≃ₗᵢ[ℝ] H) (v : H) (δ : ℝ)
    (hδ : 0 ≤ δ) (hTest : Tests U v δ) :
    ‖(slotPrefix (slotFixed U wholeColLetter) 2)ᗮ.starProjection v‖ ≤ 16 * δ := by
  let U₀ := U.comp (embedElem (horizontalIndices ⟨0, by omega⟩ hq))
  have he : slotPrefix (slotFixed U wholeColLetter) 2 = fixed U₀ allTranslations :=
    (horizontal_prefix_eq hp hq U).symm
  rw [orthogonal_projection_eq he v]
  exact horizontal hX U₀ v δ hδ (tests_restrict _ U v δ hTest)

theorem full_rectangle (hX : Fintype.card X = 3) (hp : 0 < p) (hq : 0 < q) (hpq : 3 ≤ p + q)
    (U : EL (Fin p) (Fin q) X →* H ≃ₗᵢ[ℝ] H) (v : H) (δ : ℝ)
    (hδ : 0 ≤ δ) (hTest : Tests U v δ) (B : Matrix (Fin p) (Fin q) (RingA X)) :
    ‖U (upper B) v - v‖ ≤ relativeFactor (p + q) * δ := by
  apply rectangular_move_of_two_slots hp hq hpq U v δ hδ
  · intro he
    exact vertical_rank_base hX he ⟨0, hq⟩ U v δ hδ hTest
  · intro he hq'
    exact horizontal_rank_base hX he hq' U v δ hδ hTest
  · intro i j hij
    exact (hTest (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij)).1
  · intro i j hij
    exact (hTest (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij)).1

end Papers.LowTotalDegree.BCSHalting.EJKassabovFullRectangle
