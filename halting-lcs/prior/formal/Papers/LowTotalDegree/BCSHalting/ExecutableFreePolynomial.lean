module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! A computable characteristic-two polynomial representation. A list of
words represents their sum. Its canonical support keeps precisely those
words occurring an odd number of times. No decision procedure on Mathlib's
abstract free algebra enters the executable normalization. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ExecutableFreePolynomial

variable {Γ : Type}

abbrev Poly (Γ : Type) := List (List Γ)
abbrev RingModel (Γ : Type) := MonoidAlgebra (ZMod 2) (FreeMonoid Γ)

def product (p q : Poly Γ) : Poly Γ := p.flatMap fun w => q.map (w ++ ·)

def support [DecidableEq Γ] : Poly Γ → Finset (List Γ)
  | [] => ∅
  | w :: p => if w ∈ support p then (support p).erase w else insert w (support p)

def isZero [DecidableEq Γ] (p : Poly Γ) : Bool := decide (support p = ∅)

noncomputable def word (w : List Γ) : RingModel Γ :=
  MonoidAlgebra.single (FreeMonoid.ofList w) 1

noncomputable def value (p : Poly Γ) : RingModel Γ := (p.map word).sum

@[simp] theorem word_nil : word ([] : List Γ) = 1 := rfl

theorem word_append (u v : List Γ) : word (u ++ v) = word u * word v := by
  simp only [word, FreeMonoid.ofList_append, MonoidAlgebra.single_mul_single, mul_one]

@[simp] theorem value_nil : value ([] : Poly Γ) = 0 := rfl

@[simp] theorem value_cons (w : List Γ) (p : Poly Γ) : value (w :: p) = word w + value p := rfl

@[simp] theorem value_append (p q : Poly Γ) : value (p ++ q) = value p + value q := by
  simp [value]

theorem value_mulWord (w : List Γ) (q : Poly Γ) :
    value (q.map (w ++ ·)) = word w * value q := by
  induction q with
  | nil => simp
  | cons u q ih => simp only [List.map_cons, value_cons, word_append, ih, mul_add]

@[simp] theorem value_product (p q : Poly Γ) : value (product p q) = value p * value q := by
  induction p with
  | nil => simp [product]
  | cons w p ih =>
    rw [product, List.flatMap_cons, value_append, value_mulWord]
    change word w * value q + value (product p q) = (word w + value p) * value q
    rw [ih, add_mul]

theorem coeff_word [DecidableEq Γ] (w u : List Γ) :
    (word w).coeff (FreeMonoid.ofList u) = if w = u then 1 else 0 := by
  classical
  unfold word
  have he : FreeMonoid.ofList w = FreeMonoid.ofList u ↔ w = u :=
    ⟨fun h => congrArg FreeMonoid.toList h, congrArg FreeMonoid.ofList⟩
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split <;> rename_i h
  · exact (ite_eq_left (he.mp h) : (if w = u then (1 : ZMod 2) else 0) = 1).symm
  · exact (ite_eq_right (fun hw => h (he.mpr hw)) :
      (if w = u then (1 : ZMod 2) else 0) = 0).symm

theorem coeff_value [DecidableEq Γ] (p : Poly Γ) (u : List Γ) :
    (value p).coeff (FreeMonoid.ofList u) = if u ∈ support p then 1 else 0 := by
  induction p with
  | nil => simp [support]
  | cons w p ih =>
    rw [value_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_word, ih]
    by_cases hwu : w = u
    · subst w
      by_cases hu : u ∈ support p
      · have hone : (1 + 1 : ZMod 2) = 0 := by decide
        simp [support, hu, hone]
      · simp [support, hu]
    · by_cases hw : w ∈ support p <;> simp [support, hwu, Ne.symm hwu, hw]

theorem isZero_iff [DecidableEq Γ] (p : Poly Γ) : isZero p = true ↔ value p = 0 := by
  rw [isZero, decide_eq_true_eq]
  constructor
  · intro h
    ext w
    rw [← FreeMonoid.ofList_toList w, coeff_value, h]
    simp
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hc := coeff_value p w
    rw [h, ite_eq_left hw] at hc
    exact zero_ne_one hc

def same [DecidableEq Γ] (p q : Poly Γ) : Bool := decide (support p = support q)

theorem same_iff [DecidableEq Γ] (p q : Poly Γ) : same p q = true ↔ value p = value q := by
  rw [same, decide_eq_true_eq]
  constructor
  · intro h
    ext w
    rw [← FreeMonoid.ofList_toList w, coeff_value, coeff_value, h]
  · intro h
    ext w
    have he : (value p).coeff (FreeMonoid.ofList w) = (value q).coeff (FreeMonoid.ofList w) :=
      congrArg (fun x : RingModel Γ => x.coeff (FreeMonoid.ofList w)) h
    rw [coeff_value, coeff_value] at he
    by_cases hp : w ∈ support p <;> by_cases hq : w ∈ support q <;> simp_all

end Papers.LowTotalDegree.BCSHalting.ExecutableFreePolynomial
