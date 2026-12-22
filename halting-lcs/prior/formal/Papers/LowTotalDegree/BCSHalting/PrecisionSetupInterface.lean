module

public import Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCompiler
import Mathlib.Tactic

/-! Direct membership interfaces for downstream precision-limit arguments. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSetupInterface

open MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch
open PrecisionGateLists PrecisionTransvectionLists PrecisionFiniteCompiler
open PrecisionConjugationTests PrecisionPOneWords MatrixSOSKazhdanInputs
open HaltingGroupWitness (Word wordInverse)
open FourRelatorCompiler (Generator)

theorem depth_values (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator) :
    values (setup n k f w).depth = semDepth (values (gateValues f w)) k :=
  depthClosure_values (gateValues f w) k

theorem top_word (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)
    (l : List (Word (PLetter (n + 1)))) (hl : l.length ≤ k)
    (hm : ∀ v ∈ l, v ∈ elementaryWords (n + 1) (setup n k f w).depth) :
    canonicalP (n + 1) l.flatten ∈ (setup n k f w).top := by
  apply selected_products
  exact (products_spec _ _ _ _).mpr ⟨l, hl, hm, rfl⟩

theorem top_elementary (n k : ℕ) (hk : 0 < k) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) (ij : OffDiagonal ((n + 1) + 3))
    (a : P) (ha : a ∈ (setup n k f w).depth) :
    canonicalP (n + 1) (elementaryWord (n + 1) ij a) ∈ (setup n k f w).top := by
  have he := top_word n k f w [elementaryWord (n + 1) ij a] hk (by
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact (elementaryWords_spec _ _ _).mpr ⟨ij, a, ha, rfl⟩)
  simpa using he

theorem pOne_elementary (n k : ℕ) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) (ij : POIndices (n + 1)) (a : P)
    (ha : a ∈ (setup n k f w).depth) :
    pOneWord n ij.val.property ij.property a ∈ (setup n k f w).pOne := by
  apply List.mem_flatMap.mpr
  exact ⟨ij, by simp, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

theorem h_conjugate (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)
    (g : Word (PLetter (n + 1))) (hg : g ∈ (setup n k f w).top) (s : HLetter (n + 1)) :
    conjugateWord (n + 1) g s ∈ (setup n k f w).h := by
  apply List.mem_flatMap.mpr
  exact ⟨g, hg, List.mem_map.mpr ⟨s, by simp, rfl⟩⟩

theorem top_multiplication_test (n k : ℕ) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) (u v t : Word (PLetter (n + 1)))
    (hu : u ∈ (setup n k f w).top) (hv : v ∈ (setup n k f w).top)
    (ht : t ∈ (setup n k f w).top)
    (he : denote (n + 1) (pLabel (n + 1)) u * denote (n + 1) (pLabel (n + 1)) v =
      denote (n + 1) (pLabel (n + 1)) t) :
    relabel (pLabel (n + 1)) (u ++ v ++ wordInverse t) ∈ (setup n k f w).directChecks := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(u, v, t),
    (multiplicationTriples_spec (n + 1) _ u v t).mpr ⟨hu, hv, ht, he⟩, rfl⟩

theorem output_le_slack {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n) :
    (output hk s h).2 ≤ PrecisionListBudget.slack k (count s) :=
  PrecisionListBudget.fold_min_le _ _

theorem setup_count_pos {n : ℕ} (s : Setup n) : 0 < count s := by
  unfold count
  omega

end Papers.LowTotalDegree.BCSHalting.PrecisionSetupInterface
