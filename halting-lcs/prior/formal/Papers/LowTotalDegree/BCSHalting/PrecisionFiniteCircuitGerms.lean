module

public import Papers.LowTotalDegree.BCSHalting.PrecisionGermGates
public import Papers.LowTotalDegree.BCSHalting.FiniteGateActionLaws
import Mathlib.Tactic

/-! The finite-module transfer and precision tester have the same
evaluated gate values. One walks the normalized signed syntax, while the
other evaluates the original syntax by binary polynomial arithmetic. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCircuitGerms

open Filter MatrixMachineWitness FourRelatorCompiler
open FiniteCircuitGates FiniteGateActionLaws
open PrecisionGateLists (algebraEquiv)

variable (T : ℕ → Wang.TileSet)

local notation "f" => (fun k j => equations (T k) j)
local notation "w" => (fun _ : ℕ => witness)

theorem nodes_normalize (p : RelatorExpr Generator) :
    nodes (FiniteCircuitGates.normalize p) =
      (PrecisionGateLists.syntaxGates p).map FiniteCircuitGates.normalize := by
  induction p <;> simp_all only [FiniteCircuitGates.normalize, nodes,
    PrecisionGateLists.syntaxGates, List.map_cons, List.map_append, List.map_nil]

theorem root_mem_layer (i : ℕ) (r : RelatorExpr Generator)
    (hr : r ∈ witness :: List.ofFn (f i)) (p : RelatorExpr Generator)
    (hp : p ∈ PrecisionGateLists.syntaxGates r) :
    p.polynomial ∈ PrecisionGermGates.layer f w i 0 := by
  refine ⟨PrecisionGateLists.evaluate p, ?_, ?_⟩
  · exact (PrecisionGateLists.mem_gateValues _ _ _).mpr
      (Or.inr ⟨r, hr, p, hp, rfl⟩)
  · exact (PrecisionGateLists.evaluate_exact p).trans
      (PrecisionGateLists.polynomial_to_model p).symm

theorem gate_mem_layer (i : ℕ) (a : A) (ha : a ∈ gateValues (T i)) :
    a ∈ PrecisionGermGates.layer f w i 0 := by
  classical
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
  have hh : e ∈ circuits (T i) := List.mem_toFinset.mp he
  rcases List.mem_append.mp hh with hl | hw
  · rcases List.mem_append.mp hl with hc | hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact (PrecisionGermGates.stages f w).zero i
      · exact (PrecisionGermGates.stages f w).one i
      · exact PrecisionGermGates.variable_at_zero f w i .x
      · exact PrecisionGermGates.variable_at_zero f w i .y
      · exact PrecisionGermGates.variable_at_zero f w i .z
    · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp hf
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      rw [nodes_normalize] at he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
      rw [eval_normalize]
      exact root_mem_layer T i (equations (T i) j)
        (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)) r hr
  · rw [nodes_normalize] at hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    rw [eval_normalize]
    exact root_mem_layer T i witness (List.mem_cons_self ..) r hr

theorem layer_mem_gate (i : ℕ) (a : A) (ha : a ∈ PrecisionGermGates.layer f w i 0) :
    a ∈ gateValues (T i) := by
  obtain ⟨p, hp, he⟩ := ha
  rcases (PrecisionGateLists.mem_gateValues _ _ _).mp hp with hc | ⟨r, hr, q, hq, rfl⟩
  · simp only [PrecisionGateLists.constants, List.mem_cons, List.not_mem_nil, or_false] at hc
    have oneEq : ExecutableFreePolynomial.value ([[]] : PrecisionGateLists.P) = 1 := by
      simp [ExecutableFreePolynomial.value, ExecutableFreePolynomial.word, MonoidAlgebra.one_def]
    have genEq (g : Generator) :
        ExecutableFreePolynomial.value ([[g]] : PrecisionGateLists.P) =
          algebraEquiv (FreeAlgebra.ι (ZMod 2) g) := by
      simpa [RelatorExpr.polynomial, RelatorExpr.eval, PrecisionGateLists.evaluate] using
        (PrecisionGateLists.evaluate_exact (.var g)).trans
          (PrecisionGateLists.polynomial_to_model (.var g)).symm
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have h : a = 0 := algebraEquiv.injective
          (by simpa [ExecutableFreePolynomial.value] using he.symm)
      exact h.symm ▸ FiniteGateActionLaws.zero_mem (T i)
    · have h : a = 1 := algebraEquiv.injective (by rw [← he, oneEq, map_one])
      exact h.symm ▸ FiniteGateActionLaws.one_mem (T i)
    · have h := algebraEquiv.injective (he.symm.trans (genEq .x))
      rw [h]
      exact gateValue_mem (T i) (e := .gen .x) (by simp [circuits])
    · have h := algebraEquiv.injective (he.symm.trans (genEq .y))
      rw [h]
      exact gateValue_mem (T i) (e := .gen .y) (by simp [circuits])
    · have h := algebraEquiv.injective (he.symm.trans (genEq .z))
      rw [h]
      exact gateValue_mem (T i) (e := .gen .z) (by simp [circuits])
  · have hEval := (PrecisionGateLists.evaluate_exact q).trans
        (PrecisionGateLists.polynomial_to_model q).symm
    have h := algebraEquiv.injective (he.symm.trans hEval)
    rw [h, show q.polynomial = (FiniteCircuitGates.normalize q).eval (FreeAlgebra.ι (ZMod 2))
      from (eval_normalize _ _).symm]
    apply gateValue_mem
    have hq' : FiniteCircuitGates.normalize q ∈ nodes (FiniteCircuitGates.normalize r) := by
      rw [nodes_normalize]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact witness_nodes_mem _ hq'
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      exact equation_nodes_mem _ j hq'

theorem gateSubring_eq (l : Filter ℕ) :
    FiniteGateGerms.gateSubring l (fun i => gateValues (T i)) =
      PrecisionGermGates.circuitSubring f w l := by
  unfold FiniteGateGerms.gateSubring PrecisionGermGates.circuitSubring
    GermGateSubring.gateSubring GermGateSubring.gateGerms
  congr 1
  ext g
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, h.mono fun i hi => gate_mem_layer T i (a i) hi⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, h.mono fun i hi => layer_mem_gate T i (a i) hi⟩


def gateRingEmbedding (l : Filter ℕ) :
    FiniteGateGerms.gateSubring l (fun i => gateValues (T i)) →+*
      PrecisionGermGates.circuitSubring f w l :=
  Subring.inclusion (gateSubring_eq T l).le

theorem gateRingEmbedding_val (l : Filter ℕ) (x : ∀ i, Gate (T i)) :
    (gateRingEmbedding T l (gateGerm l T x)).val = ((fun i => (x i).val) : Germ l A) := rfl

end Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCircuitGerms
