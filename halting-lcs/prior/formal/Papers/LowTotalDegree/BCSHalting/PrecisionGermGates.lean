module
public import Papers.LowTotalDegree.BCSHalting.GermGateSubring
public import Papers.LowTotalDegree.BCSHalting.PrecisionGateLists
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! The bounded-expression germ subring for the actual finite polynomial
circuits, with their canonicalized finite sets of gate values. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionGermGates
open Filter MatrixMachineWitness PrecisionGateLists GermGateSubring
open FourRelatorCompiler (Generator)

variable {ι : Type} (f : ι → Fin 4 → RelatorExpr Generator) (w : ι → RelatorExpr Generator)

def layer (i : ι) (d : ℕ) : Set A := algebraEquiv ⁻¹' values (B (f i) (w i) d)

theorem layer_succ (i : ι) (d : ℕ) :
    layer f w i (d + 1) =
      layer f w i d ∪ {r | ∃ a ∈ layer f w i d, ∃ b ∈ layer f w i d, r = a + b ∨ r = a * b} := by
  ext r
  change algebraEquiv r ∈ values (B (f i) (w i) (d + 1)) ↔ _
  simp only [B, depthClosure, oneLevel_values, Set.mem_union, Set.mem_ofPred_eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨algebraEquiv.symm a, by simpa [layer, B] using ha,
      algebraEquiv.symm b, by simpa [layer, B] using hb, ?_⟩
    rcases h with h | h
    · exact Or.inl (algebraEquiv.injective (by simpa using h))
    · exact Or.inr (algebraEquiv.injective (by simpa using h))
  · rintro ⟨a, ha, b, hb, h | h⟩
    · exact ⟨algebraEquiv a, ha, algebraEquiv b, hb, Or.inl (by rw [h, map_add])⟩
    · exact ⟨algebraEquiv a, ha, algebraEquiv b, hb, Or.inr (by rw [h, map_mul])⟩

theorem layer_monotone (i : ι) : Monotone (layer f w i) :=
  monotone_nat_of_le_succ fun d => by
    rw [layer_succ]
    exact Set.subset_union_left

def stages : GateStages ι A where
  values := layer f w
  mono := layer_monotone f w
  zero i := by
    change algebraEquiv 0 ∈ values (B (f i) (w i) 0)
    exact ⟨[], by simp [B, depthClosure, gateValues, constants], by simp⟩
  one i := by
    change algebraEquiv 1 ∈ values (B (f i) (w i) 0)
    refine ⟨[[]], by simp [B, depthClosure, gateValues, constants], ?_⟩
    simp [ExecutableFreePolynomial.value, ExecutableFreePolynomial.word, MonoidAlgebra.one_def]
  add i d x y hx hy := by
    change x + y ∈ layer f w i (d + 1)
    rw [layer_succ]
    exact Or.inr ⟨x, hx, y, hy, Or.inl rfl⟩
  mul i d x y hx hy := by
    change x * y ∈ layer f w i (d + 1)
    rw [layer_succ]
    exact Or.inr ⟨x, hx, y, hy, Or.inr rfl⟩
  neg i d x hx := by
    rw [CharTwo.neg_eq]
    exact layer_monotone f w i (Nat.le_succ d) hx

abbrev circuitSubring (ω : Filter ι) := gateSubring ω (stages f w)

theorem available_representatives (ω : Filter ι) (depth : ι → ℕ)
    (hdepth : ∀ d : ℕ, ∀ᶠ i in ω, d ≤ depth i) :
    ∃ g : circuitSubring f w ω → ι → A,
      (∀ x, (g x : Germ ω A) = x.val) ∧
      ∀ x, ∀ᶠ i in ω, ∃ p ∈ B (f i) (w i) (depth i),
        algebraEquiv.symm (ExecutableFreePolynomial.value p) = g x i := by
  obtain ⟨g, hg, hav⟩ := gate_representatives ω (stages f w) depth hdepth
  refine ⟨g, hg, fun x => (hav x).mono ?_⟩
  rintro i ⟨p, hp, he⟩
  exact ⟨p, hp, algebraEquiv.symm_apply_eq.mpr he⟩


theorem gate_at_zero (i : ι) (p : RelatorExpr Generator)
    (hp : p ∈ w i :: List.ofFn (f i)) : p.polynomial ∈ layer f w i 0 := by
  refine ⟨evaluate p, (mem_gateValues _ _ _).mpr (Or.inr ⟨p, hp, p, mem_syntaxGates p, rfl⟩), ?_⟩
  exact (evaluate_exact p).trans (polynomial_to_model p).symm

theorem marked_mem (ω : Filter ι) :
    ((fun i => (w i).polynomial) : Germ ω A) ∈ circuitSubring f w ω := by
  apply Subring.subset_closure
  exact ⟨_, rfl, Eventually.of_forall (fun i => gate_at_zero f w i (w i) (List.mem_cons_self ..))⟩

theorem relation_mem (ω : Filter ι) (j : Fin 4) :
    ((fun i => (f i j).polynomial) : Germ ω A) ∈ circuitSubring f w ω := by
  apply Subring.subset_closure
  exact ⟨_, rfl, Eventually.of_forall (fun i => gate_at_zero f w i (f i j)
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))⟩

theorem variable_at_zero (i : ι) (j : Generator) :
    FreeAlgebra.ι (ZMod 2) j ∈ layer f w i 0 := by
  have hval : algebraEquiv (FreeAlgebra.ι (ZMod 2) j) =
      ExecutableFreePolynomial.value ([[j]] : P) := by
    simpa [RelatorExpr.polynomial, RelatorExpr.eval, evaluate] using
      (polynomial_to_model (.var j)).trans (evaluate_exact (.var j)).symm
  refine ⟨[[j]], ?_, hval.symm⟩
  apply (mem_gateValues _ _ _).mpr
  left
  cases j <;> simp [constants]

theorem constant_mem (ω : Filter ι) (a : A) :
    ((fun _ : ι => a) : Germ ω A) ∈ circuitSubring f w ω := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    fin_cases r
    · exact (circuitSubring f w ω).zero_mem
    · exact (circuitSubring f w ω).one_mem
  | grade1 j =>
    apply Subring.subset_closure
    exact ⟨_, rfl, Eventually.of_forall (fun i => variable_at_zero f w i j)⟩
  | mul x y hx hy =>
    rw [show ((fun _ : ι => x * y) : Germ ω A) =
      ((fun _ : ι => x) : Germ ω A) * ((fun _ : ι => y) : Germ ω A) from rfl]
    exact (circuitSubring f w ω).mul_mem hx hy
  | add x y hx hy =>
    rw [show ((fun _ : ι => x + y) : Germ ω A) =
      ((fun _ : ι => x) : Germ ω A) + ((fun _ : ι => y) : Germ ω A) from rfl]
    exact (circuitSubring f w ω).add_mem hx hy

end Papers.LowTotalDegree.BCSHalting.PrecisionGermGates
