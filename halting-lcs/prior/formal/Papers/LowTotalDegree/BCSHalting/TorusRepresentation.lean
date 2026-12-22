module

public import Papers.LowTotalDegree.BCSHalting.TilingRingAction
public import Papers.LowTotalDegree.BCSHalting.WangTorus
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TorusRepresentation

variable {X I : Type*}

abbrev Space (X : Type*) := X → Option X → ZMod 2
abbrev End (X : Type*) := Module.End (ZMod 2) (Space X)

/-- A vector supported on summand a moves to the inverse image of a.
Conjugation of a diagonal operator therefore reads the positive step. -/
def translate (h : Equiv.Perm X) : Space X ≃ₗ[ZMod 2] Space X where
  toFun z a c := z (h a) c
  invFun z a c := z (h.symm a) c
  left_inv z := by funext a c; simp
  right_inv z := by funext a c; simp
  map_add' z w := rfl
  map_smul' r z := rfl

def e : End X where
  toFun z a c := if c.isNone then z a c else 0
  map_add' z w := by funext a c; cases c <;> simp
  map_smul' r z := by funext a c; cases c <;> simp

def shift (h : Equiv.Perm X) : End X where
  toFun z a c := match c with
    | none => 0
    | some c => z a (some (h.symm c))
  map_add' z w := by funext a c; cases c <;> simp
  map_smul' r z := by funext a c; cases c <;> simp

def v [DecidableEq X] : End X where
  toFun z a c := if c = some a then z a none else 0
  map_add' z w := by funext a c; by_cases hc : c = some a <;> simp [hc]
  map_smul' r z := by funext a c; by_cases hc : c = some a <;> simp [hc]

def tile [DecidableEq I] (f : X → I) (i : I) : End X where
  toFun z a c := if f a = i then z a c else 0
  map_add' z w := by funext a c; by_cases hc : f a = i <;> simp [hc]
  map_smul' r z := by funext a c; by_cases hc : f a = i <;> simp [hc]

def conj (h : Equiv.Perm X) (A : End X) : End X :=
  (translate h).toLinearMap * A * (translate h).symm.toLinearMap

theorem translate_conj_v [DecidableEq X] (h : Equiv.Perm X) :
    conj h v = shift h * v := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | none => rfl
  | some y =>
    change (if some y = some (h a) then z (h.symm (h a)) none else 0) =
      if some (h.symm y) = some a then z a none else 0
    simp only [Option.some.injEq, Equiv.symm_apply_apply, Equiv.symm_apply_eq h]

theorem translate_conj_tile [DecidableEq I] (h : Equiv.Perm X) (f : X → I) (i : I) :
    conj h (tile f i) = tile (f ∘ h) i := by
  apply LinearMap.ext
  intro z
  funext a c
  change (if f (h a) = i then z (h.symm (h a)) c else 0) =
    if f (h a) = i then z a c else 0
  rw [Equiv.symm_apply_apply]

theorem forbidden_product_zero [DecidableEq I] (h : Equiv.Perm X) (f : X → I)
    (H : I → I → Prop) (hf : ∀ a, H (f a) (f (h a))) (i k : I) (hforbid : ¬ H i k) :
    (e * tile f i) * (e * conj h (tile f k)) = 0 := by
  rw [translate_conj_tile]
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | some c => rfl
  | none =>
    change (if f a = i then (if f (h a) = k then z a none else 0) else 0) = 0
    split_ifs with hi hk
    · exact (hforbid (hi ▸ hk ▸ hf a)).elim
    · rfl
    · rfl

theorem corner_projection_nonzero [Nonempty X] : (e : End X) ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty X›
  intro h
  have hh := congrArg (fun A : End X => A (fun _ _ => 1) a none) h
  change (1 : ZMod 2) = 0 at hh
  exact one_ne_zero hh

theorem corner_projection_idempotent : (e : End X) * e = e := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c <;> rfl

theorem corner_shift_inverse (h : Equiv.Perm X) :
    shift h.symm * shift h = 1 - e ∧ shift h * shift h.symm = 1 - e := by
  constructor <;> apply LinearMap.ext <;> intro z <;> funext a c
  · cases c with
    | none => exact (sub_self (z a none)).symm
    | some y =>
      change z a (some (h.symm (h.symm.symm y))) = z a (some y) - 0
      simp
  · cases c with
    | none => exact (sub_self (z a none)).symm
    | some y =>
      change z a (some (h.symm.symm (h.symm y))) = z a (some y) - 0
      simp

theorem translate_conj_e (h : Equiv.Perm X) : conj h (e : End X) = e := by
  apply LinearMap.ext
  intro z
  funext a c
  change (if c.isNone then z (h.symm (h a)) c else 0) =
    if c.isNone then z a c else 0
  rw [Equiv.symm_apply_apply]

theorem translate_conj_shift (h k : Equiv.Perm X) : conj h (shift k) = shift k := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | none => rfl
  | some y =>
    change z (h.symm (h a)) (some (k.symm y)) = z a (some (k.symm y))
    rw [Equiv.symm_apply_apply]

def link [Fintype X] [DecidableEq I] (f : X → I) (i : I) : End X where
  toFun z a c := if c.isNone then ∑ y, if f y = i then z a (some y) else 0 else 0
  map_add' z w := by
    funext a c
    cases c with
    | none =>
      simp only [Option.isNone, ite_true, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by by_cases hy : f y = i <;> simp [hy]
    | some c => simp
  map_smul' r z := by
    funext a c
    cases c with
    | none =>
      simp only [Option.isNone, ite_true, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by by_cases hy : f y = i <;> simp [hy]
    | some c => simp

theorem link_mul_v [Fintype X] [DecidableEq X] [DecidableEq I] (f : X → I) (i : I) :
    link f i * v = e * tile f i := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | some c => rfl
  | none =>
    change (∑ y, if f y = i then (if some y = some a then z a none else 0) else 0) =
      if f a = i then z a none else 0
    rw [Finset.sum_eq_single a]
    · simp
    · intro y _ hy; simp [hy]
    · simp

theorem translate_conj_link [Fintype X] [DecidableEq I] (h : Equiv.Perm X) (f : X → I) (i : I) :
    conj h (link f i) = link f i := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | some c => rfl
  | none =>
    change (∑ y, if f y = i then z (h.symm (h a)) (some y) else 0) =
      ∑ y, if f y = i then z a (some y) else 0
    simp only [Equiv.symm_apply_apply]

theorem tile_partition [Fintype I] [DecidableEq I] (f : X → I) :
    ∑ i, tile f i = 1 := by
  apply LinearMap.ext
  intro z
  funext a c
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  change (∑ i, if f a = i then z a c else 0) = z a c
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem tile_product [DecidableEq I] (f : X → I) (i j : I) :
    tile f i * tile f j = if i = j then tile f i else 0 := by
  apply LinearMap.ext
  intro z
  funext a c
  change (if f a = i then (if f a = j then z a c else 0) else 0) =
    (if i = j then tile f i else 0) z a c
  by_cases hij : i = j
  · subst j; by_cases hi : f a = i <;> simp [tile, hi]
  · by_cases hi : f a = i <;> simp [hij, hi]

theorem end_finite [Finite X] : Finite (End X) :=
  Finite.of_injective (fun L : End X => (L : Space X → Space X)) LinearMap.coe_injective

theorem translate_units_commute (h k : Equiv.Perm X) (hh : Commute h k) :
    Commute ((translate h).toLinearMap) ((translate k).toLinearMap) := by
  apply LinearMap.ext
  intro z
  funext a c
  change z (k (h a)) c = z (h (k a)) c
  exact congrArg (fun x => z x c) (congrFun (congrArg DFunLike.coe hh.eq.symm) a)

theorem shifts_commute (h k : Equiv.Perm X) (hh : Commute h k) :
    Commute (shift h) (shift k) := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | none => rfl
  | some y =>
    change z a (some (k.symm (h.symm y))) = z a (some (h.symm (k.symm y)))
    have hh' := congrArg Inv.inv hh.eq
    rw [mul_inv_rev, mul_inv_rev] at hh'
    exact congrArg (fun x => z a (some x)) (congrFun (congrArg DFunLike.coe hh') y)

theorem tile_commutes_e [DecidableEq I] (f : X → I) (i : I) :
    Commute (tile f i) e := by
  apply LinearMap.ext
  intro z
  funext a c
  by_cases ha : f a = i <;> cases c <;> simp [tile, e, ha]

theorem tile_commutes_v [DecidableEq X] [DecidableEq I] (f : X → I) (i : I) :
    Commute (tile f i) v := by
  apply LinearMap.ext
  intro z
  funext a c
  by_cases ha : f a = i <;> by_cases hc : c = some a <;>
    simp [v, tile, ha, hc]

theorem tile_commutes_shift [DecidableEq I] (f : X → I) (i : I) (h : Equiv.Perm X) :
    Commute (tile f i) (shift h) := by
  apply LinearMap.ext
  intro z
  funext a c
  by_cases ha : f a = i <;> cases c <;> simp [shift, tile, ha]

theorem tile_commutes_link [Fintype X] [DecidableEq I] (f : X → I) (i j : I) :
    Commute (tile f i) (link f j) := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | some c => by_cases ha : f a = i <;> simp [link, tile, ha]
  | none =>
    by_cases ha : f a = i
    · simp [link, tile, ha]
    · simp only [mul_apply_eq_comp, link, tile, ha, Option.isNone, ite_true, ite_false,
        LinearMap.coe_mk, AddHom.coe_mk]
      simp

def translationUnit (h : Equiv.Perm X) : (End X)ˣ where
  val := (translate h).toLinearMap
  inv := (translate h).symm.toLinearMap
  val_inv := by ext; simp
  inv_val := by ext; simp

theorem translationUnit_commute (h k : Equiv.Perm X) (hh : Commute h k) :
    Commute (translationUnit h) (translationUnit k) :=
  Units.ext (translate_units_commute h k hh).eq

theorem shift_on_complement (h : Equiv.Perm X) :
    (1 - e) * shift h * (1 - e) = shift h := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | none => change (0 : ZMod 2) - 0 = 0; simp
  | some y => change z a (some (h.symm y)) - 0 - 0 = z a (some (h.symm y)); simp

theorem v_between_corners [DecidableEq X] : (1 - e) * (v : End X) * e = v := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | none => change (0 : ZMod 2) - 0 = 0; simp
  | some y =>
    change (if some y = some a then z a none else 0) - 0 =
      if some y = some a then z a none else 0
    exact sub_zero _

theorem link_between_corners [Fintype X] [DecidableEq I] (f : X → I) (i : I) :
    e * link f i * (1 - e) = link f i := by
  apply LinearMap.ext
  intro z
  funext a c
  cases c with
  | some c => rfl
  | none =>
    change (∑ y, if f y = i then z a (some y) - 0 else 0) =
      ∑ y, if f y = i then z a (some y) else 0
    simp only [sub_zero]

def torusHorizontal (m n : ℕ) : Equiv.Perm (Fin (m+1) × Fin (n+1)) :=
  Equiv.prodCongr (Equiv.addRight (1 : Fin (m+1))) (Equiv.refl _)

def torusVertical (m n : ℕ) : Equiv.Perm (Fin (m+1) × Fin (n+1)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (1 : Fin (n+1)))

theorem torus_steps_commute (m n : ℕ) : Commute (torusHorizontal m n) (torusVertical m n) := by
  apply Equiv.ext
  intro x
  rfl

/-- The finite representation reads the legal neighbor at both seams of
the supplied torus. The result concerns the exact forbidden products. -/
theorem torus_forbidden_products (T : Wang.TileSet) (m n : ℕ)
    (f : Wang.TorusLayout T m n) (hf : Wang.torusValid T m n f) :
    let F := fun a : Fin (m+1) × Fin (n+1) => f a.1 a.2
    (∀ i k, ¬ Wang.WangTile.HMatches (T.get i) (T.get k) →
      (e * tile F i) * (e * conj (torusHorizontal m n) (tile F k)) = 0) ∧
    (∀ i k, ¬ Wang.WangTile.VMatches (T.get i) (T.get k) →
      (e * tile F i) * (e * conj (torusVertical m n) (tile F k)) = 0) := by
  dsimp only
  constructor
  · exact forbidden_product_zero (torusHorizontal m n) (fun a => f a.1 a.2)
      (fun i k => Wang.WangTile.HMatches (T.get i) (T.get k)) (fun a => (hf a.1 a.2).1)
  · exact forbidden_product_zero (torusVertical m n) (fun a => f a.1 a.2)
      (fun i k => Wang.WangTile.VMatches (T.get i) (T.get k)) (fun a => (hf a.1 a.2).2)

end Papers.LowTotalDegree.BCSHalting.TorusRepresentation
