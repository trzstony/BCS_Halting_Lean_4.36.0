module
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! A fixed finite matrix shape commutes with forming algebraic
germs. Only finite simultaneous agreement of entries is needed. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.AlgebraicGermMatrices
open Filter Matrix Finset
open scoped BigOperators
variable {ι n R : Type} [Fintype n] [DecidableEq n] [Semiring R] (ω : Filter ι)

def entries (x : Germ ω (Matrix n n R)) : Matrix n n (Germ ω R) :=
  fun a b => Germ.map (fun X => X a b) x

omit [Fintype n] [DecidableEq n] [Semiring R] in
theorem entries_coe (f : ι → Matrix n n R) (a b : n) :
    entries ω (f : Germ ω (Matrix n n R)) a b = (fun i => f i a b : ι → R) := rfl

def entriesHom : Germ ω (Matrix n n R) →+* Matrix n n (Germ ω R) where
  toFun := entries ω
  map_zero' := rfl
  map_one' := by
    ext a b
    change ((fun _ : ι => (1 : Matrix n n R) a b) : Germ ω R) =
      (1 : Matrix n n (Germ ω R)) a b
    by_cases h : a = b <;> simp [Matrix.one_apply, h] <;> rfl
  map_add' x y := by
    induction x using Germ.inductionOn with
    | _ f =>
      induction y using Germ.inductionOn with
      | _ g => rfl
  map_mul' x y := by
    induction x using Germ.inductionOn with
    | _ f =>
      induction y using Germ.inductionOn with
      | _ g =>
        ext a b
        change ((fun i => (f i * g i) a b) : Germ ω R) =
          (entries ω (f : Germ ω (Matrix n n R)) *
            entries ω (g : Germ ω (Matrix n n R))) a b
        rw [Matrix.mul_apply]
        simp only [entries_coe]
        simp only [← Germ.coe_mul]
        calc
          _ = Germ.coeAddHom ω (∑ j, fun i => f i a j * g i j b) := by
            apply congrArg Germ.ofFun
            funext i
            simp [Matrix.mul_apply]
          _ = _ := map_sum (Germ.coeAddHom ω) _ _

theorem entries_injective : Function.Injective (entriesHom (n := n) (R := R) ω) := by
  intro x y h
  induction x using Germ.inductionOn with
  | _ f =>
    induction y using Germ.inductionOn with
    | _ g =>
      apply Germ.coe_eq.mpr
      have he (a b : n) : ∀ᶠ i in ω, f i a b = g i a b := by
        have hh := congrArg (fun A : Matrix n n (Germ ω R) => A a b) h
        exact Germ.coe_eq.mp hh
      have hn : ∀ᶠ i in ω, ∀ a b : n, f i a b = g i a b := by
        simp only [Filter.eventually_all]; exact he
      exact hn.mono fun _ hi => Matrix.ext hi

theorem entries_surjective : Function.Surjective (entriesHom (n := n) (R := R) ω) := by
  classical
  intro Q
  have h (a b : n) : ∃ f : ι → R, (f : Germ ω R) = Q a b := Quotient.exists_rep _
  choose f hf using h
  let A (i : ι) : Matrix n n R := fun a b => f a b i
  refine ⟨A, ?_⟩
  ext a b
  exact hf a b

def equiv : Germ ω (Matrix n n R) ≃+* Matrix n n (Germ ω R) :=
  RingEquiv.ofBijective (entriesHom ω) ⟨entries_injective ω, entries_surjective ω⟩

end Papers.LowTotalDegree.BCSHalting.AlgebraicGermMatrices
