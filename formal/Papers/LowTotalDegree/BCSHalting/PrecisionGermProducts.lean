module
public import Papers.LowTotalDegree.BCSHalting.PrecisionGermGates
public import Papers.LowTotalDegree.BCSHalting.PrecisionTransvectionLists
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineSubgroups
public import Papers.LowTotalDegree.BCSHalting.GermWordCoverage
import Mathlib.Tactic

/-! Concrete participation of all short signed elementary words in the
selected precision matrix list, including the empty word. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionGermProducts
open MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open PrecisionGateLists PrecisionTransvectionLists MatrixRationalSOSSearch MatrixSOSKazhdanInputs
open FiniteMatrixSpecialization
open HaltingGroupWitness (Word value value_append)

abbrev Root (n : ℕ) := OffDiagonal (n + 3) × P

def rootMatrix (n : ℕ) (a : Root n) : (Matrix (Fin (n + 3)) (Fin (n + 3)) A)ˣ :=
  transvectionUnit a.1.val.1 a.1.val.2 a.1.property
    (algebraEquiv.symm (ExecutableFreePolynomial.value a.2))

theorem signed_rootMatrix (n : ℕ) (a : Root n × Bool) :
    GermWordCoverage.signed (rootMatrix n) a = rootMatrix n a.1 := by
  rcases a with ⟨a, b⟩
  cases b
  · rfl
  · change (rootMatrix n a)⁻¹ = rootMatrix n a
    have h : rootMatrix n a * rootMatrix n a = 1 :=
      transvectionUnit_involutory a.1.property (CharTwo.add_self_eq_zero _)
    calc
      _ = (rootMatrix n a)⁻¹ * (rootMatrix n a * rootMatrix n a) := by rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel, one_mul]

def actualFactors (n : ℕ) (v : List (Root n × Bool)) : List (Word (PLetter n)) :=
  v.map fun a => elementaryWord n a.1.1 a.1.2

theorem flatten_value (n : ℕ) (v : List (Root n × Bool)) :
    value (pValue n) (actualFactors n v).flatten =
      topEmbed n (GermWordCoverage.word (rootMatrix n) v) := by
  induction v with
  | nil => simp [actualFactors, GermWordCoverage.word, HaltingGroupWitness.value]
  | cons a v ih =>
    simp only [actualFactors, List.map_cons, List.flatten_cons, value_append,
      GermWordCoverage.word, List.prod_cons, map_mul, signed_rootMatrix] at ih ⊢
    rw [ih, elementaryWord_value, rootMatrix, topEmbed_single]

theorem selected_word (n k : ℕ) (D : List P) (lambda : List (Word (PLetter n)))
    (v : List (Root n × Bool)) (hd : v.length ≤ k) (hv : ∀ a ∈ v, a.1.2 ∈ D) :
    ∃ t ∈ selected n k D lambda,
      value (pValue n) t = topEmbed n (GermWordCoverage.word (rootMatrix n) v) := by
  let w := (actualFactors n v).flatten
  have h : w ∈ products n k D := by
    apply (products_spec n k D w).mpr
    refine ⟨actualFactors n v, by simpa [actualFactors] using hd, ?_, rfl⟩
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact (elementaryWords_spec n D _).mpr ⟨a.1.1, a.1.2, hv a ha, rfl⟩
  refine ⟨canonicalP n w, selected_products n k D lambda h, ?_⟩
  exact (congrArg Subtype.val (canonicalP_spec n w)).trans (flatten_value n v)

end Papers.LowTotalDegree.BCSHalting.PrecisionGermProducts
