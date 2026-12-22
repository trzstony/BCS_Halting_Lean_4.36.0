module

public import Mathlib.Order.PrimeSeparator
public import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Tactic

/-! Boolean-algebra evaluation of finite cylinders, independent of
their coordinate support or presentation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractCylinderBoolean

open Order Set MeasureTheory
open scoped symmDiff

variable {B G : Type*} [BooleanAlgebra B]

/-- Prime ideals are used only to check the algebraic identities. No
countable or probabilistic property of this point space is assumed. -/
def Points (B : Type*) [BooleanAlgebra B] := {I : Ideal B // I.IsPrime}

def repr (b : B) : Set (Points B) := {p | b ∉ p.val}

theorem repr_injective : Function.Injective (repr (B := B)) := by
  have h (a b : B) (hEq : repr a = repr b) : a ≤ b := by
    by_contra hab
    have hd : Disjoint (PFilter.principal a : Set B) (Ideal.principal b : Set B) := by
      refine Set.disjoint_left.mpr fun x hx hy => hab ?_
      exact (PFilter.mem_principal.mp hx).trans (Ideal.mem_principal.mp hy)
    obtain ⟨J, hPrime, hLe, hDis⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
    have ha : a ∉ J := fun ha => Set.disjoint_left.mp hDis
      (PFilter.mem_principal.mpr le_rfl) ha
    have hb : b ∈ J := Ideal.mem_of_mem_of_le Ideal.mem_principal_self hLe
    have hma : (⟨J, hPrime⟩ : Points B) ∈ repr a := ha
    rw [hEq] at hma
    exact hma hb
  intro a b hab
  exact le_antisymm (h a b hab) (h b a hab.symm)

theorem repr_bot : repr (⊥ : B) = ∅ := by
  ext x
  exact iff_false_intro (fun h => h x.val.bot_mem)

theorem repr_top : repr (⊤ : B) = Set.univ := by
  ext x
  exact iff_true_intro (Ideal.isProper_iff_top_notMem.mp x.property.toIsProper)

theorem repr_sup (a b : B) : repr (a ⊔ b) = repr a ∪ repr b := by
  ext x
  change (a ⊔ b ∉ x.val) ↔ (a ∉ x.val ∨ b ∉ x.val)
  rw [Ideal.sup_mem_iff]
  tauto

theorem repr_inf (a b : B) : repr (a ⊓ b) = repr a ∩ repr b := by
  ext x
  change (a ⊓ b ∉ x.val) ↔ (a ∉ x.val ∧ b ∉ x.val)
  have he : a ⊓ b ∈ x.val ↔ a ∈ x.val ∨ b ∈ x.val :=
    ⟨x.property.mem_or_mem,
      fun h => h.elim (x.val.lower inf_le_left) (x.val.lower inf_le_right)⟩
  rw [he]
  tauto

theorem repr_compl (a : B) : repr aᶜ = (repr a)ᶜ := by
  ext x
  change (aᶜ ∉ x.val) ↔ ¬ a ∉ x.val
  have ht : a ⊔ aᶜ ∉ x.val := by
    rw [sup_compl_eq_top]
    exact Ideal.isProper_iff_top_notMem.mp x.property.toIsProper
  have hb : a ⊓ aᶜ ∈ x.val := by rw [inf_compl_eq_bot]; exact x.val.bot_mem
  rw [Ideal.sup_mem_iff] at ht
  have hh := x.property.mem_or_mem hb
  tauto

/-- Symbolic sign orbit written on the prime ideals, only for algebraic evaluation. -/
def bits (b : G → B) (p : Points B) (g : G) : Bool := by
  classical
  exact decide (p ∈ repr (b g))

private theorem repr_finset_inf {ι : Type*} (s : Finset ι) (f : ι → B) (p : Points B) :
    p ∈ repr (s.inf f) ↔ ∀ i ∈ s, p ∈ repr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [repr_top]
  | insert i s hi ih => simp [Finset.inf_insert, repr_inf, ih]

private theorem repr_finset_sup {ι : Type*} (s : Finset ι) (f : ι → B) (p : Points B) :
    p ∈ repr (s.sup f) ↔ ∃ i ∈ s, p ∈ repr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [repr_bot]
  | insert i s hi ih => simp [Finset.sup_insert, repr_sup, ih]

/-- Boolean event of a finite set of sign patterns. -/
def evaluate (b : G → B) (I : Finset G) (S : Set (I → Bool)) : B := by
  classical
  exact (Finset.univ.filter (· ∈ S)).sup fun q =>
    Finset.univ.inf fun i : I => if q i then b i else (b i)ᶜ

theorem repr_evaluate (b : G → B) (I : Finset G) (S : Set (I → Bool)) :
    repr (evaluate b I S) = (bits b) ⁻¹' cylinder I S := by
  classical
  ext x
  simp only [evaluate, repr_finset_sup, Finset.mem_filter, Finset.mem_univ,
    true_and, repr_finset_inf, Set.mem_preimage, mem_cylinder]
  have hLit (q : I → Bool) (i : I) :
      x ∈ repr (if q i then b i else (b i)ᶜ) ↔ bits b x i = q i := by
    cases h : q i <;> simp [bits, repr_compl]
  constructor
  · rintro ⟨q, hq, he⟩
    have hEq : I.restrict (bits b x) = q := funext fun i => (hLit q i).mp (he i True.intro)
    exact hEq.symm ▸ hq
  · intro hs
    refine ⟨I.restrict (bits b x), hs, fun i _ => ?_⟩
    exact (hLit (I.restrict (bits b x)) i).mpr rfl

/-- A cylinder has one Boolean evaluation, independent of the chosen
coordinate set and the list of patterns presenting it. -/
theorem evaluate_congr (b : G → B) {I J : Finset G} {S : Set (I → Bool)} {D : Set (J → Bool)}
    (h : cylinder (α := fun _ : G => Bool) I S = cylinder J D) :
    evaluate b I S = evaluate b J D := by
  apply repr_injective
  rw [repr_evaluate, repr_evaluate, h]

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractCylinderBoolean
