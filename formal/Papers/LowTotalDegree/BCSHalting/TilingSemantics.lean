module

public import Papers.LowTotalDegree.BCSHalting.TilingRelators
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Finset

namespace TilingWitness

def assignment {T : Wang.TileSet} {R : Type*} [Ring R] (W : TilingWitness T R) :
    TilingGenerator T.length → R
  | .e => W.e
  | .v => W.v
  | .s j a => W.s j a
  | .t j false => W.translate j
  | .t j true => ↑(W.translate j)⁻¹
  | .u i => W.u i
  | .q i => W.Q i

end TilingWitness

private theorem all_fin {n} (p : Fin n → Prop) :
    (∀ a ∈ List.finRange n, p a) ↔ ∀ a, p a :=
  ⟨fun h a => h a (List.mem_finRange a), fun h a _ => h a⟩

private theorem all_if_single {A : Type*} (p : A → Prop) (b : Prop)
    [Decidable b] (a : A) :
    (∀ x ∈ (if b then [] else [a]), p x) ↔ (¬ b → p a) := by
  by_cases h : b <;> simp [h]

private theorem sum_finRange {R : Type*} [AddCommMonoid R] {n} (f : Fin n → R) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih,
      Fin.sum_univ_succ]
    rfl

open RelatorExpr in
private theorem eval_cond {G : Type} {R : Type*} [Ring R] (f : G → R)
    (p : Prop) [Decidable p] (a : RelatorExpr G) :
    eval f (if p then a else 0) = if p then eval f a else 0 := by
  split <;> simp only [eval_zero, *]

open RelatorExpr in
/-- The executable relator list vanishes exactly on assignments from a
model of the Step 1 relations, when the assigned corner is nonzero. -/
theorem tilingRelators_vanish_iff {T : Wang.TileSet} {R : Type*} [Ring R]
    (f : TilingGenerator T.length → R) (he : f .e ≠ 0) :
    (∀ p ∈ tilingRelators T, eval f p = 0) ↔
      ∃ W : TilingWitness T R, W.assignment = f := by
  simp only [tilingRelators, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, List.forall_mem_cons, all_fin, all_if_single,
    List.not_mem_nil, false_implies, implies_true, and_true, eval_sub, eval_cond,
    eval_sum, List.map_map, Function.comp_apply, eval, sum_finRange, sub_eq_zero]
  constructor
  · rintro ⟨⟨⟨hei, hv, hsc, htc, hqs⟩, hj⟩, hi⟩
    have hj₁ (j : Fin 2) := (hj j).1.1.1
    have hj₂ (j : Fin 2) := (hj j).1.1.2
    let tr (j : Fin 2) : Rˣ :=
      ⟨f (.t j false), f (.t j true), (hj₁ j).2.2.2.1, (hj₁ j).2.2.1⟩
    have conj (j) (a : R) :
        ringUnitConj (tr j) a = f (.t j false) * a * f (.t j true) := rfl
    refine ⟨{
      e := f .e
      s := fun j a => f (.s j a)
      v := f .v
      u := fun i => f (.u i)
      Q := fun i => f (.q i)
      translate := tr
      nonzero := he
      idem := hei
      sSupport := fun j a => by
        cases a
        · exact (hj₂ j).1
        · exact (hj₂ j).2
      sLeftInv := fun j => (hj₁ j).1
      sRightInv := fun j => (hj₁ j).2.1
      sCommute := hsc
      vSupport := hv
      uSupport := fun i => (hi i).1.1.1
      translateCommute := Units.ext htc
      fixE := fun j => (conj j _).trans (hj₁ j).2.2.2.2.1
      fixS := fun j k a => by
        cases a
        · exact (conj j _).trans (((hj j).1.2 k).1)
        · exact (conj j _).trans (((hj j).1.2 k).2)
      fixU := fun j i => (conj j _).trans ((hj j).2 i)
      moveV := fun j => (conj j _).trans (hj₁ j).2.2.2.2.2
      qMul := fun i k => (hi i).2 k |>.1.1.1
      qSum := hqs
      qCommE := fun i => (hi i).1.1.2.1
      qCommS := fun i j a => by
        cases a
        · exact ((hi i).1.2 j).1
        · exact ((hi i).1.2 j).2
      qCommU := fun i k => (hi i).2 k |>.1.1.2
      qCommV := fun i => (hi i).1.1.2.2.1
      qFactor := fun i => (hi i).1.1.2.2.2
      forbiddenH := fun i k hh => (hi i).2 k |>.1.2 hh
      forbiddenV := fun i k hh => (hi i).2 k |>.2 hh }, ?_⟩
    funext g
    cases g with
    | t j a => cases a <;> rfl
    | _ => rfl
  · rintro ⟨W, rfl⟩
    refine ⟨⟨⟨W.idem, W.vSupport, W.sCommute.eq, ?_, W.qSum⟩, ?_⟩, ?_⟩
    · exact congrArg (fun u : Rˣ => (u : R)) W.translateCommute.eq
    · intro j
      exact ⟨⟨⟨⟨W.sLeftInv j, W.sRightInv j, (W.translate j).inv_val,
        (W.translate j).val_inv, W.fixE j, W.moveV j⟩, W.sSupport j false, W.sSupport j true⟩,
        fun k => ⟨W.fixS j k false, W.fixS j k true⟩⟩, W.fixU j⟩
    · intro i
      exact ⟨⟨⟨W.uSupport i, (W.qCommE i).eq, (W.qCommV i).eq, W.qFactor i⟩,
        fun j => ⟨(W.qCommS i j false).eq, (W.qCommS i j true).eq⟩⟩,
        fun k => ⟨⟨⟨W.qMul i k, (W.qCommU i k).eq⟩, W.forbiddenH i k⟩,
          W.forbiddenV i k⟩⟩

/-- The canonical polynomial presentation, before the matrix-unit packing,
has a finite image separating e exactly when there is a periodic tiling. -/
theorem doubly_periodic_iff_finite_relator_model (T : Wang.TileSet) :
    Wang.HasDoublyPeriodicTiling T ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (φ : FreeAlgebra (ZMod 2) (TilingGenerator T.length) →ₐ[ZMod 2] R),
        φ (FreeAlgebra.ι (ZMod 2) .e) ≠ 0 ∧
        ∀ p ∈ tilingRelators T, φ p.polynomial = 0 := by
  rw [TilingWitness.doubly_periodic_iff_finite_algebra]
  constructor
  · rintro ⟨R, hR, hA, hF, ⟨W⟩⟩
    refine ⟨R, hR, hA, hF, FreeAlgebra.lift (ZMod 2) W.assignment, ?_, ?_⟩
    · rw [FreeAlgebra.lift_ι_apply]
      exact W.nonzero
    · intro p hp
      rw [RelatorExpr.lift_polynomial]
      exact (tilingRelators_vanish_iff W.assignment W.nonzero).2 ⟨W, rfl⟩ p hp
  · rintro ⟨R, hR, hA, hF, φ, hφ, hrel⟩
    let f := fun x => φ (FreeAlgebra.ι (ZMod 2) x)
    have he : f .e ≠ 0 := hφ
    have hLift : FreeAlgebra.lift (ZMod 2) f = φ := by
      ext x
      exact FreeAlgebra.lift_ι_apply f x
    obtain ⟨W, _⟩ := (tilingRelators_vanish_iff f he).1 (fun p hp => by
      rw [← RelatorExpr.lift_polynomial, hLift]
      exact hrel p hp)
    exact ⟨R, hR, hA, hF, ⟨W⟩⟩

end Papers.LowTotalDegree.BCSHalting
