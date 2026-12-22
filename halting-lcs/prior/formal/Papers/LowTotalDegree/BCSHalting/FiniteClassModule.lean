module

public import Papers.LowTotalDegree.BCSHalting.FiniteCodeClasses
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-! Pull the binary additive laws of the exact limiting code back to
the finite classes on one large set. No approximate associativity or
uniform a priori linearity on the individual coordinates is required. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteClassModule

open Filter
open FiniteCodeClasses (Data eventually_all_of_sections)

variable {I : Type*} {l : Filter I} {S : I → Type*} {C : Type*}
variable (D : Data l S C)

noncomputable def read [∀ i, Finite (S i)] (a : ∀ i, D.Class i) : C :=
  D.correct (fun i => D.minRepresentative (a i))

theorem eventually_eq_iff_read_eq [l.NeBot] [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    (a b : ∀ i, D.Class i) :
    (∀ᶠ i in l, a i = b i) ↔ read D a = read D b := by
  simpa only [read, D.minRepresentative_class] using D.eventual_quotient_eq_iff_correct
    (fun i => D.minRepresentative (a i)) (fun i => D.minRepresentative (b i))

/-- To be supplied by the convergence of the actual rounded operations:
their action on arbitrary class sequences computes the exact limiting
sum and constant zero. -/
structure AddTransfer [AddCommGroup C] [∀ i, Finite (S i)] where
  add : ∀ i, D.Class i → D.Class i → D.Class i
  zero : ∀ i, D.Class i
  read_add : ∀ a b : ∀ i, D.Class i, read D (fun i => add i (a i) (b i)) = read D a + read D b
  read_zero : read D zero = 0

/-- These four exact laws suffice to put the binary module structure on
a coordinate; both inverse and subtraction are determined. -/
structure BinaryAddLaws {V : Type*} (add : V → V → V) (zero : V) : Prop where
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero

/-- Install the exact group law without replacing the coordinate carrier
or interpreting finite operations via a different representation. -/
abbrev BinaryAddLaws.addCommGroup {V : Type*} {add : V → V → V} {zero : V}
    (h : BinaryAddLaws add zero) : AddCommGroup V := by
  let _ : Add V := ⟨add⟩
  let _ : Zero V := ⟨zero⟩
  let _ : Neg V := ⟨id⟩
  exact { AddGroup.ofLeftAxioms h.assoc h.zero_add h.add_self with add_comm := h.comm }

theorem BinaryAddLaws.doubled_zero {V : Type*} {add : V → V → V} {zero : V}
    (h : BinaryAddLaws add zero) :
    letI := h.addCommGroup
    ∀ a : V, (2 : ℕ) • a = 0 := by
  let _ : AddCommGroup V := h.addCommGroup
  intro a
  exact (two_nsmul a).trans (h.add_self a)

abbrev BinaryAddLaws.binaryModule {V : Type*} {add : V → V → V} {zero : V}
    (h : BinaryAddLaws add zero) : @Module (ZMod 2) V _ h.addCommGroup.toAddCommMonoid :=
  @AddCommGroup.zmodModule 2 V h.addCommGroup h.doubled_zero

theorem AddTransfer.eventually_binary_laws [l.NeBot]
    [AddCommGroup C] [Module (ZMod 2) C] [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    (K : AddTransfer D) : ∀ᶠ i in l, BinaryAddLaws (K.add i) (K.zero i) := by
  let _ (i : I) : Nonempty (D.Class i) := ⟨K.zero i⟩
  have htwo (a : C) : a + a = 0 := by
    simpa only [one_smul] using
      (show (1 : ZMod 2) • a + (1 : ZMod 2) • a = 0 by
        rw [← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul])
  have hAssoc : ∀ᶠ i in l, ∀ p : D.Class i × D.Class i × D.Class i,
      K.add i (K.add i p.1 p.2.1) p.2.2 = K.add i p.1 (K.add i p.2.1 p.2.2) := by
    apply eventually_all_of_sections
    intro p
    exact (eventually_eq_iff_read_eq D _ _).mpr (by simp only [K.read_add, add_assoc])
  have hComm : ∀ᶠ i in l, ∀ p : D.Class i × D.Class i,
      K.add i p.1 p.2 = K.add i p.2 p.1 := by
    apply eventually_all_of_sections
    intro p
    exact (eventually_eq_iff_read_eq D _ _).mpr (by simp only [K.read_add, add_comm])
  have hZero : ∀ᶠ i in l, ∀ p : D.Class i, K.add i (K.zero i) p = p := by
    apply eventually_all_of_sections
    intro p
    exact (eventually_eq_iff_read_eq D _ _).mpr (by simp only [K.read_add, K.read_zero, zero_add])
  have hSelf : ∀ᶠ i in l, ∀ p : D.Class i, K.add i p p = K.zero i := by
    apply eventually_all_of_sections
    intro p
    exact (eventually_eq_iff_read_eq D _ _).mpr (by simp only [K.read_add, K.read_zero, htwo])
  filter_upwards [hAssoc, hComm, hZero, hSelf] with i ha hc hz hs
  exact ⟨fun a b c => ha (a, b, c), fun a b => hc (a, b), hz, hs⟩

end Papers.LowTotalDegree.BCSHalting.FiniteClassModule
