module
public import Papers.LowTotalDegree.BCSHalting.PrecisionGermProducts
public import Papers.LowTotalDegree.BCSHalting.ElementaryGermAction
import Mathlib.Tactic

/-! The actual circuit stages and selected short matrix words supply
every finite algebraic word needed in the induced tracial action. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCircuitAction
open Filter MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open PrecisionGateLists PrecisionGermGates PrecisionTransvectionLists
open ElementaryGermAction GermWordCoverage
open FourRelatorCompiler (Generator)
open HaltingGroupWitness (Word value)

variable {ι : Type} (ω : Filter ι) (n : ℕ)
variable (f : ι → Fin 4 → RelatorExpr Generator) (w : ι → RelatorExpr Generator)
variable (depth : ι → ℕ) (lambda : List (Word (PLetter n)))

abbrev S := circuitSubring f w ω
abbrev R := ElementaryGermAction.Root ω (S ω f w) (Fin (n + 3))
abbrev UnitsTop := (Matrix (Fin (n + 3)) (Fin (n + 3)) A)ˣ

def letters (g : S ω f w → ι → A) (i : ι) : Set (R ω n f w) :=
  {a | ∃ p ∈ B (f i) (w i) (depth i),
    algebraEquiv.symm (ExecutableFreePolynomial.value p) = g a.2 i}

def available (i : ι) : Set (UnitsTop n) :=
  {x | ∃ v ∈ selected n (depth i) (B (f i) (w i) (depth i)) lambda,
    value (pValue n) v = topEmbed n x}

theorem eligible (g : S ω f w → ι → A) (i : ι) (v : List (R ω n f w × Bool))
    (hd : v.length ≤ depth i) (hv : ∀ a ∈ v, a.1 ∈ letters ω n f w depth g i) :
    word (fun a => generator ω (S ω f w) g a i) v ∈ available n f w depth lambda i := by
  classical
  let D := B (f i) (w i) (depth i)
  let ok (a : R ω n f w × Bool) (p : P) :=
    p ∈ D ∧ algebraEquiv.symm (ExecutableFreePolynomial.value p) = g a.1.2 i
  let pick (a : R ω n f w × Bool) : P := if h : ∃ p, ok a p then h.choose else []
  have hpick (a : R ω n f w × Bool) (ha : a ∈ v) : ok a (pick a) := by
    have he : ∃ p, ok a p := hv a ha
    rw [show pick a = he.choose from dite_eq_left he]
    exact he.choose_spec
  let mapRoot (a : R ω n f w × Bool) : PrecisionGermProducts.Root n × Bool :=
    ((a.1.1, pick a), a.2)
  have hw : word (PrecisionGermProducts.rootMatrix n) (v.map mapRoot) =
      word (fun a => generator ω (S ω f w) g a i) v := by
    simp only [word, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    rcases a with ⟨a, b⟩
    have h := (hpick (a, b) ha).2
    simp only [Function.comp_apply, signed, mapRoot, PrecisionGermProducts.rootMatrix, generator]
    rw [h]
  obtain ⟨t, ht, he⟩ := PrecisionGermProducts.selected_word n (depth i) D lambda
    (v.map mapRoot) (by simpa only [List.length_map] using hd) (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (hpick b hb).1)
  exact ⟨t, ht, he.trans (congrArg (topEmbed n) hw)⟩

/-- Instantiate the tested-list action using exactly the selected compiler
list, once its local polar unitaries satisfy the uniform test budgets. -/
theorem exists_representation (dim : ι → ℕ)
    (T : GrowingLocalAction.Tests (G := UnitsTop n) ω dim)
    (hT : ∀ i, available n f w depth lambda i ⊆ T.available i)
    (hd : ∀ d : ℕ, ∀ᶠ i in ω, d ≤ depth i) :
    ∃ g : S ω f w → ι → A, (∀ b, (g b : Germ ω A) = b.val) ∧
      ∃ ρ : EL (n := Fin (n + 3)) ω (S ω f w) →*
          TracialUnitaryQuotient.GroupQuotient ω dim,
        ∀ a : R ω n f w, ρ (root ω (S ω f w) a) =
          TracialUnitaryQuotient.q ω dim (fun i => T.value i (generator ω (S ω f w) g a i)) := by
  obtain ⟨g, hg, ha⟩ := available_representatives f w ω depth hd
  let L : GermWordAction.WordLists (A := R ω n f w) ω dim T :=
    ⟨letters ω n f w depth g, depth, generator ω (S ω f w) g, fun a => ha a.2, hd,
      fun i v hlen hv => hT i (eligible ω n f w depth lambda g i v hlen hv)⟩
  exact ⟨g, hg, representation ω (S ω f w) dim T g hg L rfl,
    representation_root ω (S ω f w) dim T g hg L rfl⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionCircuitAction
