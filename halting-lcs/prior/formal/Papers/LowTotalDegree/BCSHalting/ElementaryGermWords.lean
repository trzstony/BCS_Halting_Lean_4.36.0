module
public import Papers.LowTotalDegree.BCSHalting.ElementaryMatrixGerms
public import Papers.LowTotalDegree.BCSHalting.GermWordCoverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryMatrixGerms
open Filter Matrix FiniteMatrixSpecialization
variable {ι n R : Type} [Fintype n] [DecidableEq n] [Ring R] (ω : Filter ι)

/-- Actual elementary generation in the matrix unit group over `R`. -/
def elementaryGroup (n R : Type) [Fintype n] [DecidableEq n] [Ring R] :
    Subgroup (Matrix n n R)ˣ :=
  Subgroup.closure {x | ∃ (i j : n) (hij : i ≠ j) (c : R), transvectionUnit i j hij c = x}

abbrev CoordinateRoot (ι n R : Type) :=
  {p : n × n // p.1 ≠ p.2} × (ι → R)

def coordinateRoot (r : CoordinateRoot ι n R) (k : ι) : (Matrix n n R)ˣ :=
  transvectionUnit r.1.val.1 r.1.val.2 r.1.property (r.2 k)

theorem image_mem_generated {x : (Matrix n n (Germ ω R))ˣ}
    (hx : x ∈ elementaryGroup n (Germ ω R)) :
    unitGerm ω x ∈ Subgroup.closure
      (Set.range fun r : CoordinateRoot ι n R => (coordinateRoot r : Germ ω (Matrix n n R)ˣ)) := by
  unfold elementaryGroup at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, c, rfl⟩ := hx
    induction c using Germ.inductionOn with
    | _ a =>
      rw [unitGerm_transvection]
      apply Subgroup.subset_closure
      exact ⟨⟨⟨(i, j), hij⟩, a⟩, rfl⟩
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul x y _ _ h₁ h₂ => rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂
  | inv x _ h => rw [map_inv]; exact Subgroup.inv_mem _ h

/-- A finite list of actual elementary matrices admits simultaneous coordinate words. -/
theorem simultaneous_coordinate_words {J : Type} [Finite J]
    (x : J → (Matrix n n (Germ ω R))ˣ) (g : J → ι → (Matrix n n R)ˣ)
    (hx : ∀ j, x j ∈ elementaryGroup n (Germ ω R))
    (hg : ∀ j, unitGerm ω (x j) = (g j : Germ ω (Matrix n n R)ˣ)) :
    ∃ w : J → List (CoordinateRoot ι n R × Bool),
      ∀ᶠ k in ω, ∀ j, GermWordCoverage.word (fun r => coordinateRoot r k) (w j) = g j k := by
  apply GermWordCoverage.simultaneous ω coordinateRoot g
  intro j
  rw [← hg j]
  exact image_mem_generated ω (hx j)

end Papers.LowTotalDegree.BCSHalting.ElementaryMatrixGerms
