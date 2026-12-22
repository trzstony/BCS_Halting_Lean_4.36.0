module

public import Papers.LowTotalDegree.BCSHalting.CornerCoordinateTransport
public import Papers.LowTotalDegree.BCSHalting.CenterCornerAtoms
public import Papers.LowTotalDegree.BCSHalting.CenterRankClassAlgebra
import Mathlib.Tactic

/-! The literal selected corner of a rank-class algebra is the rank
algebra on the classes marked by the chosen block mask. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterMaskedRankModel

open Matrix Finset CenterBlockTwirl CenterBlockAtoms CenterAtomTransport CenterRankClassAlgebra
open CenterSignRounding CenterMarkovBoundary CenterHeldAgreement CenterCornerAtoms
open CornerTraceScaling CornerBasisTransfer CornerCoordinateMatrix CoordinateCornerUnitary
open CornerExpectationCoordinates CornerCoordinateTransport
open scoped BigOperators Matrix.Norms.Frobenius

variable {J m : Type} [Fintype J] [DecidableEq J] [Fintype m] [DecidableEq m]
variable (n r : J → ℕ) (s : J → Bool)

abbrev FullIndex := Σ j : J, Fin (n j) × Fin (r j)
abbrev Marked := {j : J // s j = true}
abbrev SmallIndex := Σ j : Marked s, Fin (n j.val) × Fin (r j.val)
abbrev nLive (j : Marked s) := n j.val
abbrev rLive (j : Marked s) := r j.val
abbrev Model := Matrix (FullIndex n r) (FullIndex n r) ℂ
abbrev Small := Matrix (SmallIndex n r s) (SmallIndex n r s) ℂ
abbrev Coeff (j : J) := Matrix (Fin (n j)) (Fin (n j)) ℂ

def mask (i : FullIndex n r) : Bool := s i.1

def projection : Model n r := coordProj (mask n r s)

def blockMask (j : J) : Coeff n j := if s j then 1 else 0

theorem cut_is_embed :
    cutProj (CenterBlockAtoms.atoms n r) s = embed n r (blockMask n s) := by
  rw [cutProj, form_eq_embed]
  congr 1
  funext j
  cases hs : s j <;> simp [blockMask, WeightedCutHilbert.indicator, hs]

theorem projection_eq_embed : projection n r s = embed n r (blockMask n s) := by
  ext ⟨j, p⟩ ⟨k, q⟩
  rw [embed_apply]
  by_cases hk : j = k
  · subst k
    rw [blockDiagonal'_apply_eq]
    by_cases hj : s j = true
    · rw [blockMask, ite_eq_left hj, map_one]
      simp [projection, coordProj, diagonal_apply, Matrix.one_apply, mask, hj]
    · rw [blockMask, ite_eq_right hj, map_zero]
      simp [projection, coordProj, diagonal_apply, mask, hj]
  · rw [blockDiagonal'_apply_ne _ _ _ hk]
    exact diagonal_apply_ne _ (fun h => hk (congrArg Sigma.fst h))

theorem cut_model : cutProj (CenterBlockAtoms.atoms n r) s = projection n r s :=
  (cut_is_embed n r s).trans (projection_eq_embed n r s).symm

variable (T : Model n r ≃⋆ₐ[ℂ] Matrix m m ℂ)

abbrev fullAtoms := mapAtoms T (CenterBlockAtoms.atoms n r)
abbrev cutAmbient := cutProj (fullAtoms n r T) s
variable (B : CornerCoordinates (cutAmbient n r s T))

theorem map_projection : T (projection n r s) = cutAmbient n r s T := by
  change T (projection n r s) =
    form (mapAtoms T (CenterBlockAtoms.atoms n r)) (WeightedCutHilbert.indicator s)
  rw [form_map, ← cut_model n r s]
  rfl

def markedSupport : SmallIndex n r s ≃ Support (mask n r s) where
  toFun x := ⟨⟨x.1.val, x.2⟩, x.1.property⟩
  invFun x := ⟨⟨x.val.1, x.property⟩, x.val.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

include B in
theorem marked_nonempty : Nonempty (Support (mask n r s)) := by
  by_contra! no
  have hm (i : FullIndex n r) : mask n r s i = false :=
    Bool.eq_false_iff.mpr (fun h => no.false ⟨i, h⟩)
  have hZ : projection n r s = 0 := by simp [projection, coordProj, hm]
  have hQ := map_projection n r s T
  rw [hZ, map_zero] at hQ
  have he := (down_apply B (cutAmbient n r s T)).trans (coords_cut B)
  have hz := congrArg (down B) hQ
  rw [map_zero, he] at hz
  let : Nonempty (Fin (rank B)) := Fin.pos_iff_nonempty.mp
    (Fintype.card_pos_iff.mpr B.nonempty)
  exact zero_ne_one hz

def modelBasis : CornerCoordinates (projection n r s) where
  W := 1
  mask := mask n r s
  nonempty := marked_nonempty n r s T B
  coord := by simp [projection]
  scale X hl hr := by
    let : Nonempty (Support (mask n r s)) := marked_nonempty n r s T B
    simpa only [Unitary.conjStarAlgAut_apply, star_one, OneMemClass.coe_one, Matrix.one_mul,
      Matrix.mul_one, projection] using normalized_reduced_eq (mask n r s) X hl hr

abbrev blockIndex : SmallIndex n r s ≃ Fin (rank (modelBasis n r s T B)) :=
  (markedSupport n r s).trans (Fintype.equivFin (Support (mask n r s)))

def cornerModel : Small n r s ≃⋆ₐ[ℂ] Space B :=
  (starReindex (blockIndex n r s T B)).trans
    (transport (modelBasis n r s T B) B T (map_projection n r s T))

theorem model_coords_eq (X : Model n r) (u v : SmallIndex n r s) :
    coords (modelBasis n r s T B) X (blockIndex n r s T B u) (blockIndex n r s T B v) =
      X ⟨u.1.val, u.2⟩ ⟨v.1.val, v.2⟩ := by
  let e := Fintype.equivFin (Support (mask n r s))
  change (action (modelBasis n r s T B)) X
    ((e.symm (e (markedSupport n r s u))).val)
    ((e.symm (e (markedSupport n r s v))).val) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change (Unitary.conjStarAlgAut ℂ _ (star 1)) X ⟨u.1.val, u.2⟩ ⟨v.1.val, v.2⟩ = _
  simp

theorem embedding_selected (X : ∀ j, Coeff n j) :
    coords (modelBasis n r s T B) (embed n r X) =
      starReindex (blockIndex n r s T B) (embed (nLive n s) (rLive r s) (fun j => X j.val)) := by
  ext p q
  obtain ⟨u, rfl⟩ := (blockIndex n r s T B).surjective p
  obtain ⟨v, rfl⟩ := (blockIndex n r s T B).surjective q
  rw [model_coords_eq]
  change embed n r X ⟨u.1.val, u.2⟩ ⟨v.1.val, v.2⟩ =
    (embed (nLive n s) (rLive r s) (fun j => X j.val))
      ((blockIndex n r s T B).symm (blockIndex n r s T B u))
      ((blockIndex n r s T B).symm (blockIndex n r s T B v))
  simp only [Equiv.symm_apply_apply, embed_apply]
  obtain ⟨u, p⟩ := u
  obtain ⟨v, q⟩ := v
  by_cases h : u = v
  · subst v
    simp only [blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ ((Subtype.val_injective).ne h),
      blockDiagonal'_apply_ne _ _ _ h]

def extend (X : ∀ j : Marked s, Coeff n j.val) (j : J) : Coeff n j :=
  if h : s j = true then X ⟨j, h⟩ else 0

omit [Fintype J] [DecidableEq J] in
theorem extend_marked (X : ∀ j : Marked s, Coeff n j.val) (j : Marked s) :
    extend n s X j.val = X j := by simp [extend, j.property]

theorem extend_supported (X : ∀ j : Marked s, Coeff n j.val) :
    projection n r s * embed n r (extend n s X) = embed n r (extend n s X) ∧
      embed n r (extend n s X) * projection n r s = embed n r (extend n s X) := by
  rw [projection_eq_embed, ← map_mul, ← map_mul]
  constructor <;> congr 1 <;> funext j <;> by_cases hs : s j = true <;>
    simp [blockMask, extend, hs]

theorem cornerModel_up_embed (X : ∀ j : Marked s, Coeff n j.val) :
    up B (cornerModel n r s T B (embed (nLive n s) (rLive r s) X)) =
      T (embed n r (extend n s X)) := by
  change up B (transport (modelBasis n r s T B) B T (map_projection n r s T)
      (starReindex (blockIndex n r s T B) (embed (nLive n s) (rLive r s) X))) = _
  rw [transport_up]
  congr 1
  have hDown : down (modelBasis n r s T B) (embed n r (extend n s X)) =
      starReindex (blockIndex n r s T B) (embed (nLive n s) (rLive r s) X) := by
    rw [down_apply, embedding_selected]
    congr 2
    exact funext (extend_marked n s X)
  rw [← hDown, up_down _ _ (extend_supported n r s X).1 (extend_supported n r s X).2]

theorem up_rank_iff (X : Space B) :
    up B X ∈ rankAlgebra n r T ↔
      X ∈ rankAlgebra (nLive n s) (rLive r s) (cornerModel n r s T B) := by
  constructor
  · intro h
    obtain ⟨Y, hY⟩ := (in_rankAlgebra n r T _).1 h
    have hu : T (embed n r Y) = up B X := hY
    refine (in_rankAlgebra (nLive n s) (rLive r s) (cornerModel n r s T B) X).2
      ⟨fun j => Y j.val, ?_⟩
    change cornerModel n r s T B (embed (nLive n s) (rLive r s) (fun j => Y j.val)) = X
    unfold cornerModel
    change down B (T (up (modelBasis n r s T B)
      (starReindex (blockIndex n r s T B) (embed (nLive n s) (rLive r s) (fun j => Y j.val))))) = X
    have hs₁ : projection n r s * embed n r Y = embed n r Y := by
      apply T.injective
      rw [map_mul]
      change T (projection n r s) * T (embed n r Y) = T (embed n r Y)
      rw [map_projection, hu, (up_support B X).1]
    have hs₂ : embed n r Y * projection n r s = embed n r Y := by
      apply T.injective
      rw [map_mul]
      change T (embed n r Y) * T (projection n r s) = T (embed n r Y)
      rw [map_projection, hu, (up_support B X).2]
    rw [← embedding_selected, ← down_apply, up_down _ _ hs₁ hs₂, hu, down_apply, coords_up]
  · intro h
    obtain ⟨Y, rfl⟩ := (in_rankAlgebra _ _ _ X).1 h
    change up B (cornerModel n r s T B (embed (nLive n s) (rLive r s) Y)) ∈ rankAlgebra n r T
    rw [cornerModel_up_embed]
    exact (in_rankAlgebra n r T _).2 ⟨extend n s Y, rfl⟩

omit [Fintype J] in
theorem extend_bits (j : Marked s) :
    extend n s (bits (nLive n s) j) = bits n j.val := by
  funext k
  by_cases hs : s k = true
  · rw [extend, dite_eq_left hs]
    by_cases he : j.val = k
    · have h : j = ⟨k, hs⟩ := Subtype.ext he
      simp [bits, h]
    · have h : j ≠ ⟨k, hs⟩ := fun h => he (congrArg Subtype.val h)
      simp [bits, h, he]
  · rw [extend, dite_eq_right hs]
    have he : j.val ≠ k := fun h => hs (h ▸ j.property)
    simp [bits, he]

theorem atom_matches (j : Marked s) :
    (mapAtoms (cornerModel n r s T B) (CenterBlockAtoms.atoms (nLive n s) (rLive r s))).p j =
      (CenterCornerAtoms.atoms (fullAtoms n r T) s B).p j.val := by
  change cornerModel n r s T B (embed (nLive n s) (rLive r s) (bits (nLive n s) j)) =
    coords B (supportedAtom (fullAtoms n r T) s j.val)
  rw [← coords_up B (cornerModel n r s T B _), cornerModel_up_embed, extend_bits,
    supportedAtom_eq, ite_eq_left j.property]
  rfl

theorem unmarked_zero (j : J) (hj : s j = false) :
    (CenterCornerAtoms.atoms (fullAtoms n r T) s B).p j = 0 := by
  change coords B (supportedAtom (fullAtoms n r T) s j) = 0
  have hz : supportedAtom (fullAtoms n r T) s j = 0 := by
    rw [supportedAtom_eq, ite_eq_right (fun h => Bool.false_ne_true (hj.symm.trans h))]
  rw [hz, ← down_apply, map_zero]

theorem full_atom_ne_zero (j : J) [NeZero (n j)] [NeZero (r j)] :
    (fullAtoms n r T).p j ≠ 0 := by
  intro he
  change T (embed n r (bits n j)) = 0 at he
  have hf := T.injective (he.trans T.map_zero.symm)
  let x : FullIndex n r := ⟨j, (0, 0)⟩
  have hEval := congrArg (fun Z : Model n r => Z x x) hf
  change embed n r (bits n j) ⟨j, (0, 0)⟩ ⟨j, (0, 0)⟩ = 0 at hEval
  rw [embed_apply, blockDiagonal'_apply_eq, bits, ite_eq_left rfl, map_one, Matrix.one_apply,
    ite_eq_left rfl] at hEval
  exact one_ne_zero hEval

theorem selected_atom_ne_zero_iff (j : J) [NeZero (n j)] [NeZero (r j)] :
    (CenterCornerAtoms.atoms (fullAtoms n r T) s B).p j ≠ 0 ↔ s j = true := by
  by_cases hj : s j = true
  · refine ⟨fun _ => hj, fun _ hZero => ?_⟩
    let X := supportedAtom (fullAtoms n r T) s j
    have hl : cutAmbient n r s T * X = X := by
      change cutAmbient n r s T * (cutAmbient n r s T * (fullAtoms n r T).p j) = _
      rw [← Matrix.mul_assoc, cutProj_sq]
      rfl
    have hr : X * cutAmbient n r s T = X := supportedAtom_right _ _ _
    change coords B X = 0 at hZero
    rw [← down_apply] at hZero
    have hX := down_inj_of_support B hl hr hZero
    change supportedAtom (fullAtoms n r T) s j = 0 at hX
    rw [supportedAtom_eq, ite_eq_left hj] at hX
    exact full_atom_ne_zero n r T j hX
  · have hf : s j = false := Bool.eq_false_iff.mpr hj
    exact ⟨fun h => False.elim (h (unmarked_zero n r s T B j hf)), fun h => False.elim (hj h)⟩

def liveEquiv [∀ j, NeZero (n j)] [∀ j, NeZero (r j)] :
    Marked s ≃ {j : J // (CenterCornerAtoms.atoms (fullAtoms n r T) s B).p j ≠ 0} :=
  Equiv.subtypeEquivRight fun j => (selected_atom_ne_zero_iff n r s T B j).symm

end Papers.LowTotalDegree.BCSHalting.CenterMaskedRankModel
