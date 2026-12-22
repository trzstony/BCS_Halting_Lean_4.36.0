module

public import Papers.LowTotalDegree.BCSHalting.TorusRepresentation
public import Papers.LowTotalDegree.BCSHalting.PeriodicWang
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Finset

/-- The generator values and defining relations of the tiling presentation
before compression to three generators. Global inverses are stored in Units. -/
structure TilingWitness (T : Wang.TileSet) (R : Type*) [Ring R] where
  e : R
  s : Fin 2 → Bool → R
  v : R
  u : Fin T.length → R
  Q : Fin T.length → R
  translate : Fin 2 → Rˣ
  nonzero : e ≠ 0
  idem : e * e = e
  sSupport : ∀ j k, (1 - e) * s j k * (1 - e) = s j k
  sLeftInv : ∀ j, s j true * s j false = 1 - e
  sRightInv : ∀ j, s j false * s j true = 1 - e
  sCommute : Commute (s 0 false) (s 1 false)
  vSupport : (1 - e) * v * e = v
  uSupport : ∀ i, e * u i * (1 - e) = u i
  translateCommute : Commute (translate 0) (translate 1)
  fixE : ∀ j, ringUnitConj (translate j) e = e
  fixS : ∀ j k a, ringUnitConj (translate j) (s k a) = s k a
  fixU : ∀ j i, ringUnitConj (translate j) (u i) = u i
  moveV : ∀ j, ringUnitConj (translate j) v = s j false * v
  qMul : ∀ i k, Q i * Q k = if i = k then Q i else 0
  qSum : ∑ i, Q i = 1
  qCommE : ∀ i, Commute (Q i) e
  qCommS : ∀ i j k, Commute (Q i) (s j k)
  qCommU : ∀ i k, Commute (Q i) (u k)
  qCommV : ∀ i, Commute (Q i) v
  qFactor : ∀ i, e * Q i = u i * v
  forbiddenH : ∀ i k, ¬ Wang.WangTile.HMatches (T.get i) (T.get k) →
    (e * Q i) * (e * ringUnitConj (translate 0) (Q k)) = 0
  forbiddenV : ∀ i k, ¬ Wang.WangTile.VMatches (T.get i) (T.get k) →
    (e * Q i) * (e * ringUnitConj (translate 1) (Q k)) = 0

namespace TilingWitness

variable {T : Wang.TileSet} {R : Type*} [Ring R]

theorem axis_tiling [Finite R] (W : TilingWitness T R) :
    Wang.HasAxisPeriodicTiling T := by
  classical
  have : Nontrivial R := nontrivial_of_ne W.e 0 W.nonzero
  have : Nonempty (Fin T.length) := by
    by_contra! hempty
    exact zero_ne_one ((Fintype.sum_empty _).symm.trans W.qSum)
  let F : Set R := {W.e} ∪ Set.range (fun jk : Fin 2 × Bool => W.s jk.1 jk.2) ∪ Set.range W.u
  have fixF (j : Fin 2) (x : R) (hx : x ∈ F) : ringUnitConj (W.translate j) x = x := by
    rcases hx with (hx | ⟨⟨k,a⟩, rfl⟩) | ⟨i,rfl⟩
    · have h : x = W.e := hx
      subst x
      exact W.fixE j
    · exact W.fixS j k a
    · exact W.fixU j i
  have commF (i : Fin T.length) (x : R) (hx : x ∈ F) : Commute (W.Q i) x := by
    rcases hx with (hx | ⟨⟨k,a⟩, rfl⟩) | ⟨k,rfl⟩
    · have h : x = W.e := hx
      subst x
      exact W.qCommE i
    · exact W.qCommS i k a
    · exact W.qCommU i k
  have hb : (1 - W.e) * (1 - W.e) = 1 - W.e := by
    simp [mul_sub, sub_mul, W.idem]
  have hv : (1 - W.e) * W.v = W.v := by
    calc
      _ = (1 - W.e) * ((1 - W.e) * W.v * W.e) :=
        congrArg ((1 - W.e) * ·) W.vSupport.symm
      _ = W.v := by rw [← mul_assoc, ← mul_assoc, hb, W.vSupport]
  exact periodic_label_of_finite_ring_image W.e (1 - W.e) W.v W.nonzero W.idem F
    (Or.inl (Or.inl rfl)) hv (W.translate 0) (W.translate 1) W.translateCommute
    (W.s 0 false) (W.s 1 false) (W.s 0 true) (W.s 1 true)
    (Or.inl (Or.inr ⟨(0,false), rfl⟩)) (Or.inl (Or.inr ⟨(1,false), rfl⟩))
    (Or.inl (Or.inr ⟨(0,true), rfl⟩)) (Or.inl (Or.inr ⟨(1,true), rfl⟩))
    (W.sLeftInv 0) (W.sLeftInv 1) (fixF 0) (fixF 1) (W.moveV 0) (W.moveV 1)
    W.Q W.u (fun i => by simpa using W.qMul i i) W.qSum
    (fun i => Or.inr ⟨i,rfl⟩) W.qFactor commF W.qCommV
    (fun i k => Wang.WangTile.HMatches (T.get i) (T.get k))
    (fun i k => Wang.WangTile.VMatches (T.get i) (T.get k)) W.forbiddenH W.forbiddenV

open TorusRepresentation in
def ofTorus (T : Wang.TileSet) (m n : ℕ) (f : Wang.TorusLayout T m n)
    (hf : Wang.torusValid T m n f) : TilingWitness T (End (Fin (m+1) × Fin (n+1))) := by
  let F := fun a : Fin (m+1) × Fin (n+1) => f a.1 a.2
  let h := fun j : Fin 2 => if j = 0 then torusHorizontal m n else torusVertical m n
  let k := fun (j : Fin 2) (a : Bool) => if a then (h j).symm else h j
  have h01 : Commute (h 0) (h 1) := by simpa [h] using torus_steps_commute m n
  refine {
    e := TorusRepresentation.e
    s := fun j a => shift (k j a)
    v := TorusRepresentation.v
    u := link F
    Q := tile F
    translate := fun j => translationUnit (h j)
    nonzero := corner_projection_nonzero
    idem := corner_projection_idempotent
    sSupport := fun j a => shift_on_complement (k j a)
    sLeftInv := fun j => by simpa [k] using (corner_shift_inverse (h j)).1
    sRightInv := fun j => by simpa [k] using (corner_shift_inverse (h j)).2
    sCommute := by simpa [k] using shifts_commute _ _ h01
    vSupport := v_between_corners
    uSupport := link_between_corners F
    translateCommute := translationUnit_commute _ _ h01
    fixE := fun j => translate_conj_e (h j)
    fixS := fun j b c => translate_conj_shift (h j) (k b c)
    fixU := fun j i => translate_conj_link (h j) F i
    moveV := fun j => by
      change conj (h j) TorusRepresentation.v = shift (h j) * TorusRepresentation.v
      exact translate_conj_v (h j)
    qMul := tile_product F
    qSum := tile_partition F
    qCommE := tile_commutes_e F
    qCommS := fun i j a => tile_commutes_shift F i (k j a)
    qCommU := tile_commutes_link F
    qCommV := tile_commutes_v F
    qFactor := fun i => (link_mul_v F i).symm
    forbiddenH := ?_
    forbiddenV := ?_ }
  · exact (torus_forbidden_products T m n f hf).1
  · exact (torus_forbidden_products T m n f hf).2

/-- Steps 1–3 of the witness lemma, at the level of assigned generators.
This concerns exact satisfiability, with no assertion about a uniform gap. -/
theorem doubly_periodic_iff_finite_algebra (T : Wang.TileSet) :
    Wang.HasDoublyPeriodicTiling T ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R),
        Nonempty (TilingWitness T R) := by
  rw [Wang.doubly_periodic_iff_finite_torus, ← Wang.axis_periodic_iff_finite_torus]
  constructor
  · intro h
    obtain ⟨m,n,hmn⟩ := (Wang.axis_periodic_iff_finite_torus T).1 h
    obtain ⟨f,hf⟩ := (Wang.torusTileableBool_eq_true T m n).1 hmn
    exact ⟨TorusRepresentation.End (Fin (m+1) × Fin (n+1)), inferInstance,
      inferInstance, TorusRepresentation.end_finite, ⟨ofTorus T m n f hf⟩⟩
  · rintro ⟨R,_,_,_,⟨W⟩⟩
    exact W.axis_tiling

end TilingWitness
end Papers.LowTotalDegree.BCSHalting
