module

public import Papers.LowTotalDegree.BCSHalting.FiniteClassModule
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic

/-! Transfer the varying coefficient actions at once. Multiplication is
only tested for triples whose product stays in the prescribed space;
no coordinate ring structure on that space and no uniform size bound
on the lists of gates are required. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSFiniteActionTransfer

open Filter FiniteCodeClasses FiniteClassModule

variable {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → Type} {C : Type*}
variable [AddCommGroup C] [Module (ZMod 2) C]
variable [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
variable (D : Data l S C) (K : AddTransfer D) (A : ι → Type)
variable [∀ i, AddCommGroup (A i)] [∀ i, One (A i)]

structure OpTransfer where
  coord : ∀ i, A i → D.Class i → D.Class i
  limit : (∀ i, A i) →+ Module.End (ZMod 2) C
  read_coord : ∀ f : ∀ i, A i, ∀ x : ∀ i, D.Class i,
    read D (fun i => coord i (f i) (x i)) = limit f (read D x)
  limit_one : limit (fun _ => 1) = 1

variable {D A} (U : OpTransfer D A)

theorem eventual_zero_one (K : AddTransfer D) :
    ∀ᶠ i in l, ∀ x, U.coord i 0 x = K.zero i ∧ U.coord i 1 x = x := by
  let _ (i : ι) : Nonempty (D.Class i) := ⟨K.zero i⟩
  have h0 : ∀ᶠ i in l, ∀ x, U.coord i 0 x = K.zero i := by
    apply eventually_all_of_sections
    intro x
    apply (eventually_eq_iff_read_eq D _ _).2
    change read D (fun i => U.coord i ((0 : ∀ i, A i) i) (x i)) = _
    rw [U.read_coord, map_zero, LinearMap.zero_apply, K.read_zero]
  have h1 : ∀ᶠ i in l, ∀ x, U.coord i 1 x = x := by
    apply eventually_all_of_sections
    intro x
    apply (eventually_eq_iff_read_eq D _ _).2
    rw [U.read_coord, U.limit_one, one_apply_eq_self]
  filter_upwards [h0, h1] with i hi hj x using ⟨hi x, hj x⟩

theorem eventual_preserves_zero (K : AddTransfer D) :
    ∀ᶠ i in l, ∀ a, U.coord i a (K.zero i) = K.zero i := by
  apply eventually_all_of_sections
  intro f
  apply (eventually_eq_iff_read_eq D _ _).2
  rw [U.read_coord, K.read_zero, map_zero]

theorem eventual_add_outputs (K : AddTransfer D) :
    ∀ᶠ i in l, ∀ a x y, U.coord i a (K.add i x y) =
      K.add i (U.coord i a x) (U.coord i a y) := by
  let _ (i : ι) : Nonempty (D.Class i) := ⟨K.zero i⟩
  have h : ∀ᶠ i in l, ∀ p : A i × D.Class i × D.Class i,
      U.coord i p.1 (K.add i p.2.1 p.2.2) =
        K.add i (U.coord i p.1 p.2.1) (U.coord i p.1 p.2.2) := by
    apply eventually_all_of_sections
    intro p
    apply (eventually_eq_iff_read_eq D _ _).2
    rw [U.read_coord, K.read_add, K.read_add, U.read_coord, U.read_coord, map_add]
  exact h.mono fun i hi a x y => hi (a,x,y)

theorem eventual_add_coefficients (K : AddTransfer D) :
    ∀ᶠ i in l, ∀ a b x, U.coord i (a+b) x =
      K.add i (U.coord i a x) (U.coord i b x) := by
  let _ (i : ι) : Nonempty (D.Class i) := ⟨K.zero i⟩
  have h : ∀ᶠ i in l, ∀ p : A i × A i × D.Class i,
      U.coord i (p.1 + p.2.1) p.2.2 =
        K.add i (U.coord i p.1 p.2.2) (U.coord i p.2.1 p.2.2) := by
    apply eventually_all_of_sections
    intro p
    apply (eventually_eq_iff_read_eq D _ _).2
    let a : ∀ i, A i := fun i => (p i).1
    let b : ∀ i, A i := fun i => (p i).2.1
    let x : ∀ i, D.Class i := fun i => (p i).2.2
    change read D (fun i => U.coord i ((a+b) i) (x i)) =
      read D (fun i => K.add i (U.coord i (a i) (x i)) (U.coord i (b i) (x i)))
    rw [U.read_coord, map_add, K.read_add, U.read_coord, U.read_coord, LinearMap.add_apply]
  exact h.mono fun i hi a b x => hi (a,b,x)

/-- An optional default triple lets one select an offending gate at
every index of a large set even when a circuit family is empty elsewhere. -/
theorem eventually_mul_gates (K : AddTransfer D) (G : ι → Type)
    (a b c : ∀ i, G i → A i)
    (hLimit : ∀ g : ∀ i, Option (G i),
      U.limit (fun i => (g i).elim 0 (c i)) =
        U.limit (fun i => (g i).elim 0 (a i)) * U.limit (fun i => (g i).elim 0 (b i))) :
    ∀ᶠ i in l, ∀ g : G i, ∀ x, U.coord i (c i g) x = U.coord i (a i g) (U.coord i (b i g) x) := by
  let _ (i : ι) : Nonempty (D.Class i) := ⟨K.zero i⟩
  have h : ∀ᶠ i in l, ∀ p : Option (G i) × D.Class i,
      U.coord i (p.1.elim 0 (c i)) p.2 =
        U.coord i (p.1.elim 0 (a i)) (U.coord i (p.1.elim 0 (b i)) p.2) := by
    apply eventually_all_of_sections
    intro p
    apply (eventually_eq_iff_read_eq D _ _).2
    rw [U.read_coord, U.read_coord, U.read_coord, hLimit (fun i => (p i).1), mul_apply_eq_comp]
  exact h.mono fun i hi g x => hi (some g,x)

end Papers.LowTotalDegree.BCSHalting.HaltingLCSFiniteActionTransfer
