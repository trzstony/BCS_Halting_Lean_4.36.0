import LiteralCoefficientBounds
import Papers.LowTotalDegree.BCSHalting.HaltingLCSRootWords
import Mathlib.Tactic

set_option autoImplicit false

/-! The actual five-way law before the additive-code tests are joined.
A seed retains its identity even if its evaluated word repeats. -/

namespace HaltingLCS.LiteralTests

open HaltingLCS.DetectingSupport
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSExtendTable HaltingLCSRootWords
open HaltingGroupWitness (Word value)
open scoped BigOperators

noncomputable section

variable (r : ℕ) (hr : 4 < r)

abbrev Root := {i : Index r × Index r // Allowed r hr i.1 i.2}
abbrev TopPair := {i : Fin r × Fin r // i.1 ≠ i.2}
abbrev Compat := {q : Root r hr × Root r hr //
  q.1.val.2 ≠ q.2.val.1 ∧ q.1.val.1 ≠ q.2.val.2}
abbrev Chain := {q : Index r × Index r × Index r //
  Allowed r hr q.1 q.2.1 ∧ Allowed r hr q.2.1 q.2.2 ∧ Allowed r hr q.1 q.2.2}
abbrev TablePattern := (Table r × Table r) ⊕ TopPair r

def i0 : Index r := .inl ⟨0, by omega⟩
def i1 : Index r := .inl ⟨1, by omega⟩
def i2 : Index r := .inl ⟨2, by omega⟩

theorem h01 : Allowed r hr (i0 r hr) (i1 r hr) :=
  topAllowed (by intro h; have he := congrArg Fin.val h; change 0 = 1 at he; omega)

theorem h12 : Allowed r hr (i1 r hr) (i2 r hr) :=
  topAllowed (by intro h; have he := congrArg Fin.val h; change 1 = 2 at he; omega)

theorem h02 : Allowed r hr (i0 r hr) (i2 r hr) :=
  topAllowed (by intro h; have he := congrArg Fin.val h; change 0 = 2 at he; omega)

instance : Nonempty (Root r hr) := ⟨⟨(i0 r hr, i1 r hr), h01 r hr⟩⟩
instance : Nonempty (Chain r hr) :=
  ⟨⟨(i0 r hr, i1 r hr, i2 r hr), h01 r hr, h12 r hr, h02 r hr⟩⟩
instance : Nonempty (Compat r hr) :=
  ⟨⟨(⟨(i0 r hr, i1 r hr), h01 r hr⟩, ⟨(i0 r hr, i1 r hr), h01 r hr⟩),
    (h01 r hr).1.symm, (h01 r hr).1⟩⟩

instance : Fintype (Root r hr) := Fintype.ofFinite _
instance : Fintype (TopPair r) := Fintype.ofFinite _
instance : Fintype (Compat r hr) := Fintype.ofFinite _
instance : Fintype (Chain r hr) := Fintype.ofFinite _
instance : Fintype (TablePattern r) := Fintype.ofFinite _

variable {A : Type} [Ring A]
variable (ΩR Ω1 Ω2 : Type)
inductive Family where
  | rel | table | comm | mul | perm
  deriving DecidableEq

def familyEquiv : Fin 5 ≃ Family where
  toFun
    | 0 => .rel
    | 1 => .table
    | 2 => .comm
    | 3 => .mul
    | _ => .perm
  invFun
    | .rel => 0
    | .table => 1
    | .comm => 2
    | .mul => 3
    | .perm => 4
  left_inv f := by fin_cases f <;> rfl
  right_inv f := by cases f <;> rfl

instance : Fintype Family := Fintype.ofEquiv (Fin 5) familyEquiv

abbrev Seeds : Family → Type
  | .rel => ΩR
  | .table => TablePattern r
  | .comm => Compat r hr × Ω2 × Ω2
  | .mul => Chain r hr × Ω1 × Ω1
  | .perm => (Permutations r × Root r hr) × Ω1

variable [Fintype ΩR] [Fintype Ω1] [Fintype Ω2]
variable [Nonempty ΩR] [Nonempty Ω1] [Nonempty Ω2]

instance (f : Family) : Fintype (Seeds r hr ΩR Ω1 Ω2 f) := by
  classical
  cases f <;> infer_instance

instance (f : Family) : Nonempty (Seeds r hr ΩR Ω1 Ω2 f) := by
  cases f <;> infer_instance

def test (sR : ΩR → A) (s1 : Ω1 → A) (s2 : Ω2 → A) :
    (f : Family) → Seeds r hr ΩR Ω1 Ω2 f → Word (HaltingLCSRootWords.Name r hr A)
  | .rel, a => relWord (i0 r hr) (i1 r hr) (h01 r hr) (sR a)
  | .table, .inl (g,h) => tableWord g h
  | .table, .inr q => idWord q.val.1 q.val.2 q.property
  | .comm, (q,a,b) => compatibleWord q.val.1.val.1 q.val.1.val.2 q.val.2.val.1 q.val.2.val.2
      q.val.1.property q.val.2.property (s2 a) (s2 b)
  | .mul, (q,a,b) => chainWord q.val.1 q.val.2.1 q.val.2.2 q.property.1 q.property.2.1
      q.property.2.2 (s1 a) (s1 b)
  | .perm, ((σ,q),a) => relabelWord σ q.val.1 q.val.2 q.property (s1 a)

omit [Fintype ΩR] [Fintype Ω1] [Fintype Ω2] [Nonempty ΩR] [Nonempty Ω1] [Nonempty Ω2] in
theorem tested {P : Set A} (sR : ΩR → A) (s1 : Ω1 → A) (s2 : Ω2 → A)
    (hR : ∀ a, sR a ∈ P) (f : Family) (a : Seeds r hr ΩR Ω1 Ω2 f) :
    Tested P (test r hr ΩR Ω1 Ω2 sR s1 s2 f a) := by
  cases f
  · exact .rel _ _ _ _ (hR a)
  · rcases a with (⟨g,h⟩ | q)
    · exact .mul g h
    · exact .identify _ _ q.property
  · rcases a with ⟨q,a,b⟩
    exact .commute _ _ _ _ _ _ q.property.1 q.property.2 _ _
  · rcases a with ⟨q,a,b⟩
    exact .chain _ _ _ _ _ _ _ _
  · rcases a with ⟨⟨σ,q⟩,a⟩
    exact .relabel σ _ _ _ _

def seedWeight (x : Σ f : Family, Seeds r hr ΩR Ω1 Ω2 f) : ℚ :=
  1 / (5 * (Fintype.card (Seeds r hr ΩR Ω1 Ω2 x.1) : ℚ))

theorem seedWeight_pos (x : Σ f : Family, Seeds r hr ΩR Ω1 Ω2 f) :
    0 < seedWeight r hr ΩR Ω1 Ω2 x := by unfold seedWeight; positivity

theorem familyWeight (f : Family) :
    (∑ a : Seeds r hr ΩR Ω1 Ω2 f, seedWeight r hr ΩR Ω1 Ω2 ⟨f,a⟩) = 1/5 := by
  have h : (Fintype.card (Seeds r hr ΩR Ω1 Ω2 f) : ℚ) ≠ 0 := by positivity
  change (∑ _ : Seeds r hr ΩR Ω1 Ω2 f,
    (1 : ℚ) / (5 * Fintype.card (Seeds r hr ΩR Ω1 Ω2 f))) = 1 / 5
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem seedWeight_normalized : ∑ x, seedWeight r hr ΩR Ω1 Ω2 x = 1 := by
  rw [Fintype.sum_sigma]
  have h : Fintype.card Family = 5 := (Fintype.card_congr familyEquiv).symm.trans (Fintype.card_fin 5)
  simp only [familyWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h]
  norm_num

end

end HaltingLCS.LiteralTests
