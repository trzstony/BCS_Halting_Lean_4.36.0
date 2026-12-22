module
public import Papers.LowTotalDegree.BCSHalting.PrecisionLocalTests
public import Papers.LowTotalDegree.BCSHalting.PrecisionTripleBudget
import Mathlib.Tactic

/-! The partial multiplication action from the numbered table itself.
The measurement labels are exactly the selected canonical top words,
and no measurements outside that finite list are required. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionTableAction
open Filter MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open PrecisionCompilerGermAction PrecisionCircuitAction PrecisionFiniteCompiler
open PrecisionTransvectionLists PrecisionLocalTests PrecisionTripleBudget MatrixRationalSOSSearch
open MatrixSOSKazhdanInputs SlofstraSixRows BaseRestrictionGap
open HaltingGroupWitness (Word value)
open FourRelatorCompiler (Generator)
open scoped Topology

variable {ι : Type} (n : ℕ)
variable (f : ι → Fin 4 → RelatorExpr Generator) (w : ι → RelatorExpr Generator) (k : ι → ℕ)

abbrev Token (i : ι) := {u : Word (PLetter (n + 1)) // u ∈ (setup n (k i) (f i) (w i)).top}
abbrev Index (i : ι) := Triple n (k i) (f i) (w i)

def entry (i : ι) (r : Index n f w k i) :
    Token n f w k i × Token n f w k i × Token n f w k i := by
  let t := (triples n (k i) (f i) (w i)).get r
  have ht : t ∈ triples n (k i) (f i) (w i) := List.get_mem ..
  let hp := (multiplicationTriples_spec _ _ _ _ _).mp ht
  exact (⟨t.1, hp.1⟩, ⟨t.2.1, hp.2.1⟩, ⟨t.2.2, hp.2.2.1⟩)

theorem entry_values (i : ι) (r : Index n f w k i) :
    ((entry n f w k i r).1.val, (entry n f w k i r).2.1.val, (entry n f w k i r).2.2.val) =
      (triples n (k i) (f i) (w i)).get r :=
  rfl

theorem exists_index (i : ι) (a b c : Token n f w k i)
    (h : value (pValue (n + 1)) a.val * value (pValue (n + 1)) b.val =
      value (pValue (n + 1)) c.val) :
    ∃ r : Index n f w k i, entry n f w k i r = (a, b, c) := by
  have ht : (a.val, b.val, c.val) ∈ triples n (k i) (f i) (w i) :=
    (multiplicationTriples_spec _ _ _ _ _).mpr ⟨a.property, b.property, c.property, Subtype.ext h⟩
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp ht
  refine ⟨r, ?_⟩
  have he := (entry_values n f w k i r).trans hr
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
    (Prod.ext (Subtype.ext (congrArg (fun t => t.2.1) he))
      (Subtype.ext (congrArg (fun t => t.2.2) he)))

variable (l : Filter ι) (dim : ι → ℕ) (V : (i : ι) → Token n f w k i → U (Fin (dim i)))

def read (i : ι) (x : UnitsTop (n + 1)) : U (Fin (dim i)) := by
  classical
  exact if h : x ∈ testCarrier n f w k i then
    V i ⟨selectedName n f w k i x, (selectedName_spec n f w k i h).1⟩ else 1

theorem read_of_word (i : ι) (x : UnitsTop (n + 1)) (a : Token n f w k i)
    (h : value (pValue (n + 1)) a.val = topEmbed (n + 1) x) :
    read n f w k dim V i x = V i a := by
  have ha : x ∈ testCarrier n f w k i := ⟨a.val, a.property, h⟩
  rw [read, dite_eq_left ha]
  apply congrArg (V i)
  exact Subtype.ext (selectedName_eq n f w k i a.property h)

def OnTable (e : ι → ℝ) : Prop :=
  ∀ i (r : Index n f w k i),
    let t := entry n f w k i r
    hsDistance (V i t.1 * V i t.2.1) (V i t.2.2) ≤ e i

theorem read_mul (e : ι → ℝ) (h : OnTable n f w k dim V e)
    (i : ι) (x y : UnitsTop (n + 1))
    (hx : x ∈ testCarrier n f w k i) (hy : y ∈ testCarrier n f w k i)
    (hxy : x * y ∈ testCarrier n f w k i) :
    hsDistance (read n f w k dim V i (x * y))
      (read n f w k dim V i x * read n f w k dim V i y) ≤ e i := by
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb, eb⟩ := hy
  obtain ⟨c, hc, ec⟩ := hxy
  obtain ⟨r, hr⟩ := exists_index n f w k i ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    (by simp only [ea, eb, ec, map_mul])
  have hh := h i r
  dsimp only at hh
  rw [hr] at hh
  rw [read_of_word n f w k dim V i x ⟨a, ha⟩ ea, read_of_word n f w k dim V i y ⟨b, hb⟩ eb,
    read_of_word n f w k dim V i (x * y) ⟨c, hc⟩ ec, hsDistance_symm]
  exact hh

def tableTests (e : ι → ℝ) (he : Tendsto e l (𝓝 0)) (h : OnTable n f w k dim V e) :
    GrowingLocalAction.Tests (G := UnitsTop (n + 1)) l dim where
  available := testCarrier n f w k
  value := read n f w k dim V
  err := e
  tends := he
  mul := read_mul n f w k dim V e h
  one := by
    intro i hi
    have hm := read_mul n f w k dim V e h i 1 1 hi hi (by simpa only [one_mul] using hi)
    let a := read n f w k dim V i 1
    change hsDistance a 1 ≤ e i
    rw [one_mul] at hm
    change hsDistance a (a * a) ≤ e i at hm
    have hv := hsDistance_left a 1 a
    rw [mul_one] at hv
    rw [hv, hsDistance_symm] at hm
    exact hm

end Papers.LowTotalDegree.BCSHalting.PrecisionTableAction
