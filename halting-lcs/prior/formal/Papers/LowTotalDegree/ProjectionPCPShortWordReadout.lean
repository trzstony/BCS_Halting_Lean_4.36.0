module

public import Papers.LowTotalDegree.ProjectionPCPShortDetection
import Mathlib.Tactic

/-! Recover the vector from its punctured word without choosing an
arbitrary codeword witness. The unit-coordinate masks are never zero. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortWordReadout

open Matrix Finset ProjectionPCPShortTables
open BCSHalting.RecoveryPuncturedDesign

variable {J : Type} [Fintype J] [DecidableEq J]

def unit (i : J) : Point J Bit :=
  ⟨Pi.single i 1, by
    intro h
    have hi := congrFun h i
    simp at hi⟩

def read (g : Point J Bit → Bit) (i : J) : Bit := g (unit i)

theorem read_trace (a : J → Bit) : read (traceWord a) = a := by
  funext i
  simp [read, traceWord, unit, dotProduct_single]

open Classical in
omit [DecidableEq J] in
theorem exists_traceWord_of_mem {F : Type} [Field F] [Fintype F] [Algebra Bit F]
    (g : Point J F → Bit) (h : g ∈ traceCode) : ∃ a : J → F, traceWord a = g := by
  unfold traceCode at h
  obtain ⟨a, _, ha⟩ := mem_image.mp h
  exact ⟨a, ha⟩

theorem trace_read (g : Point J Bit → Bit) (h : g ∈ traceCode) : traceWord (read g) = g := by
  obtain ⟨a, ha⟩ := exists_traceWord_of_mem g h
  rw [← ha, read_trace]

theorem read_mask (g : Point J Bit → Bit) (h : g ∈ traceCode) (r : Point J Bit) :
    read g ⬝ᵥ r.val = g r := by
  have he := congrFun (trace_read g h) r
  simpa only [traceWord, Algebra.trace_self_apply] using he

end Papers.LowTotalDegree.ProjectionPCPShortWordReadout
