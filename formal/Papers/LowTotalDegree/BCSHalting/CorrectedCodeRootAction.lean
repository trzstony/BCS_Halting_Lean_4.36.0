module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! The algebraic part of §7's action on corrected signs. The root
identities are stated pointwise, so a linear action of the elementary
matrix roots can supply them directly. The code here is characterized by
its coordinate family and the exact elementary-root tests. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CorrectedCodeRootAction

variable (I A M : Type*) [Ring A] [AddCommGroup M] [Module (ZMod 2) M]

/-- A linear action of the elementary roots with the required Steinberg
relations. Roots are only used off the diagonal. -/
structure Roots where
  act : I → I → A → Module.End (ZMod 2) M
  fresh : ∀ i j k : I, ∃ t, t ≠ i ∧ t ≠ j ∧ t ≠ k
  zero : ∀ i j, i ≠ j → ∀ x, act i j 0 x = x
  add : ∀ i j, i ≠ j → ∀ a b x, act i j (a + b) x = act i j a (act i j b x)
  commute : ∀ i j k l, i ≠ j → k ≠ l → j ≠ k → l ≠ i →
    ∀ a b x, act i j a (act k l b x) = act k l b (act i j a x)
  chain : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b x,
    act i j a (act j k b x) = act i k (a * b) (act j k b (act i j a x))

/-- At least four indices suffice for every fresh-column choice above. -/
theorem fresh_of_card [Fintype I] (hCard : 4 ≤ Fintype.card I) (i j k : I) :
    ∃ t, t ≠ i ∧ t ≠ j ∧ t ≠ k := by
  classical
  have hlt : ({i, j, k} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_three (lt_of_lt_of_le (by decide) hCard)
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨t, by simpa using ht⟩

variable {I A M} (R : Roots I A M)

/-- The coordinates of a corrected codeword: off-column elements are
fixed and the binary elementary additions act on the columns. -/
structure Good (u : I → M) : Prop where
  fixed : ∀ i j k, i ≠ j → k ≠ j → ∀ a, R.act i j a (u k) = u k
  unit : ∀ i j, i ≠ j → R.act i j 1 (u j) = u j + u i

/-- The exact code is a binary submodule of column families. -/
def code : Submodule (ZMod 2) (I → M) where
  carrier := {u | Good R u}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := by
    intro u v hu hv
    change Good R u at hu
    change Good R v at hv
    constructor
    · intro i j k hij hkj a
      change R.act i j a (u k + v k) = u k + v k
      rw [map_add, hu.fixed i j k hij hkj a, hv.fixed i j k hij hkj a]
    · intro i j hij
      change R.act i j 1 (u j + v j) = (u j + v j) + (u i + v i)
      rw [map_add, hu.unit i j hij, hv.unit i j hij]
      abel
  smul_mem' := by
    intro z u hu
    change Good R u at hu
    constructor
    · intro i j k hij hkj a
      change R.act i j a (z • u k) = z • u k
      rw [map_smul, hu.fixed i j k hij hkj a]
    · intro i j hij
      change R.act i j 1 (z • u j) = z • u j + z • u i
      rw [map_smul, hu.unit i j hij, smul_add]

/-- The same translated coordinate is obtained from any distinct column.
Applying the chain relation to the third coordinate gives this directly. -/
theorem column_independent (u : I → M) (hu : Good R u) (a : A)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) :
    R.act i j a (u j) - u j = R.act i k a (u k) - u k := by
  by_cases hjk : j = k
  · subst k
    rfl
  have hkj : k ≠ j := Ne.symm hjk
  have h := R.chain i j k hij hik hjk a 1 (u k)
  rw [mul_one, hu.fixed i j k hij hkj a, hu.unit j k hjk,
    map_add, map_add, hu.fixed i j k hij hkj a, hu.fixed i k j hik hjk a] at h
  calc
    R.act i j a (u j) - u j = (u k + R.act i j a (u j)) - (u k + u j) := by abel
    _ = (R.act i k a (u k) + u j) - (u k + u j) := congrArg (fun x => x - (u k + u j)) h
    _ = R.act i k a (u k) - u k := by abel

noncomputable def other (i : I) : I := Classical.choose (R.fresh i i i)

private theorem other_ne (i : I) : i ≠ other R i :=
  (Classical.choose_spec (R.fresh i i i)).1.symm

noncomputable def translated (a : A) (u : I → M) (i : I) : M :=
  R.act i (other R i) a (u (other R i)) - u (other R i)

theorem translated_eq (u : I → M) (hu : Good R u) (a : A) {i j : I} (hij : i ≠ j) :
    translated R a u i = R.act i j a (u j) - u j :=
  column_independent R u hu a i (other R i) j (other_ne R i) hij

/-- Roots in other columns fix the translated coordinate uniformly. -/
theorem translated_fixed (u : I → M) (hu : Good R u) (a b : A)
    (i l m : I) (hlm : l ≠ m) (hmi : m ≠ i) :
    R.act l m b (translated R a u i) = translated R a u i := by
  obtain ⟨j, hji, hjl, hjm⟩ := R.fresh i l m
  rw [translated_eq R u hu a hji.symm, map_sub,
    R.commute l m i j hlm hji.symm hmi hjl,
    hu.fixed l m j hlm hjm b]

/-- Exact off-diagonal translation rule (equation (module) in §7). -/
theorem translated_chain (u : I → M) (hu : Good R u) (a b : A)
    (l i : I) (hli : l ≠ i) :
    R.act l i b (translated R a u i) =
      translated R a u i + translated R (b * a) u l := by
  obtain ⟨j, hjl, hji, _⟩ := R.fresh l i i
  rw [translated_eq R u hu a hji.symm, map_sub, R.chain l i j hli hjl.symm hji.symm,
    hu.fixed l i j hli hji b]
  have hf := translated_fixed R u hu a (b * a) i l j hjl.symm hji
  have hs : R.act l j (b * a) (R.act i j a (u j)) =
      translated R a u i + R.act l j (b * a) (u j) := by
    calc
      R.act l j (b * a) (R.act i j a (u j)) =
          R.act l j (b * a) (translated R a u i + u j) := by
            rw [translated_eq R u hu a hji.symm, sub_add_cancel]
      _ = _ := by rw [map_add, hf]
  rw [hs, translated_eq R u hu a hji.symm, translated_eq R u hu (b * a) hjl.symm]
  abel

/-- The translated coordinates are again good. -/
theorem translated_good (u : I → M) (hu : Good R u) (a : A) :
    Good R (translated R a u) where
  fixed i j k hij hkj b := translated_fixed R u hu a b k i j hij hkj.symm
  unit i j hij := by rw [translated_chain R u hu a 1 i j hij, one_mul]

noncomputable def op (a : A) : Module.End (ZMod 2) (code R) where
  toFun u := ⟨translated R a u, translated_good R u u.property a⟩
  map_add' u v := by
    apply Subtype.ext
    funext i
    change R.act i (other R i) a (u.val (other R i) + v.val (other R i)) -
      (u.val (other R i) + v.val (other R i)) =
      (R.act i (other R i) a (u.val (other R i)) - u.val (other R i)) +
      (R.act i (other R i) a (v.val (other R i)) - v.val (other R i))
    rw [map_add]
    abel
  map_smul' z u := by
    apply Subtype.ext
    funext i
    change R.act i (other R i) a (z • u.val (other R i)) - z • u.val (other R i) =
      z • (R.act i (other R i) a (u.val (other R i)) - u.val (other R i))
    rw [map_smul, smul_sub]

theorem op_apply (a : A) (u : code R) {i j : I} (hij : i ≠ j) :
    (op R a u).val i = R.act i j a (u.val j) - u.val j :=
  translated_eq R u u.property a hij

theorem op_zero : op R 0 = 0 := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext i
  change (op R 0 u).val i = 0
  rw [op_apply R 0 u (other_ne R i), R.zero i (other R i) (other_ne R i), sub_self]

theorem op_one : op R 1 = 1 := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext i
  change (op R 1 u).val i = u.val i
  have hu : Good R u := u.property
  rw [op_apply R 1 u (other_ne R i), hu.unit i (other R i) (other_ne R i)]
  abel

theorem op_add (a b : A) : op R (a + b) = op R a + op R b := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext i
  change (op R (a + b) u).val i = (op R a u).val i + (op R b u).val i
  let j := other R i
  have hij : i ≠ j := other_ne R i
  have hu : Good R u := u.property
  rw [op_apply R (a + b) u hij, R.add i j hij]
  have h : R.act i j a (u.val j) - u.val j = (op R a u).val i :=
    (op_apply R a u hij).symm
  have hf := translated_fixed R u hu b a i i j hij hij.symm
  change R.act i j a ((op R b u).val i) = (op R b u).val i at hf
  calc
    R.act i j a (R.act i j b (u.val j)) - u.val j =
        R.act i j a ((op R b u).val i + u.val j) - u.val j := by
          rw [op_apply R b u hij, sub_add_cancel]
    _ = _ := by
      rw [map_add, hf, ← h]
      abel

theorem op_mul (a b : A) : op R (a * b) = op R a * op R b := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext i
  change (op R (a * b) u).val i = (op R a (op R b u)).val i
  let j := other R i
  have hij : i ≠ j := other_ne R i
  have hs := translated_chain R u u.property b a i j hij
  change R.act i j a ((op R b u).val j) =
    (op R b u).val j + (op R (a * b) u).val i at hs
  rw [op_apply R a (op R b u) hij, hs]
  abel

/-- The exact code carries the unital action of its source ring. -/
noncomputable def representation : A →+* Module.End (ZMod 2) (code R) where
  toFun := op R
  map_zero' := op_zero R
  map_one' := op_one R
  map_add' := op_add R
  map_mul' := op_mul R

/-- The first coordinate can represent the entire tuple: all other
coordinates are recovered by an elementary unit translation. -/
def evaluate (i : I) : code R →ₗ[ZMod 2] M where
  toFun u := u.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_injective (i : I) : Function.Injective (evaluate R i) := by
  intro u v huv
  change u.val i = v.val i at huv
  apply Subtype.ext
  funext j
  by_cases hji : j = i
  · simpa only [hji] using huv
  · have hu : Good R u := u.property
    have hv : Good R v := v.property
    have heq := congrArg (R.act j i 1) huv
    rw [hu.unit j i hji, hv.unit j i hji, huv] at heq
    exact add_left_cancel heq

theorem representation_evaluate (a : A) (u : code R) {i j : I} (hij : i ≠ j) :
    evaluate R i (representation R a u) =
      R.act i j a (evaluate R j u) - evaluate R j u :=
  op_apply R a u hij

/-- A killed relation at the distinguished elementary root kills the
entire code, since evaluation at its row is injective. -/
theorem representation_kill (a : A) {i j : I} (hij : i ≠ j)
    (h : ∀ x, R.act i j a x = x) : representation R a = 0 := by
  apply LinearMap.ext
  intro u
  apply evaluate_injective R i
  rw [representation_evaluate R a u hij, h, sub_self, LinearMap.zero_apply, map_zero]

/-- A single detected sign in the distinguished root certifies nonzero
action of the witness in the extracted module. -/
theorem representation_detect (a : A) (u : code R) {i j : I} (hij : i ≠ j)
    (h : R.act i j a (evaluate R j u) ≠ evaluate R j u) :
    representation R a ≠ 0 := by
  intro heq
  apply h
  apply sub_eq_zero.mp
  rw [← representation_evaluate R a u hij, heq, LinearMap.zero_apply, map_zero]

end Papers.LowTotalDegree.BCSHalting.CorrectedCodeRootAction
