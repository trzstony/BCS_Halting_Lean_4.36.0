module
public import Papers.LowTotalDegree.BCSHalting.ElementaryGermWords
public import Papers.LowTotalDegree.BCSHalting.GermWordAction
import Mathlib.Tactic

/-! The tested word-list construction for the actual elementary group
over a subring of algebraic germs, as opposed to the whole germ ring. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryGermAction
open Filter Matrix FiniteMatrixSpecialization ElementaryMatrixGerms
open GermWordAction GermWordCoverage

variable {ι n R : Type} [Fintype n] [DecidableEq n] [Ring R] (ω : Filter ι)
variable (B : Subring (Germ ω R))

abbrev EL := elementaryGroup n B

abbrev Root (n : Type) := {p : n × n // p.1 ≠ p.2} × B

theorem coefficient_representatives :
    ∃ f : B → ι → R, ∀ b, (f b : Germ ω R) = b.val := by
  classical
  exact ⟨fun b => (Quotient.exists_rep b.val).choose,
    fun b => (Quotient.exists_rep b.val).choose_spec⟩


def generator (f : B → ι → R) (a : Root ω B n) (i : ι) : (Matrix n n R)ˣ :=
  transvectionUnit a.1.val.1 a.1.val.2 a.1.property (f a.2 i)

def coordinateMap : EL (n := n) ω B →* Germ ω (Matrix n n R)ˣ :=
  (unitGerm ω).comp ((specialize B.subtype).comp (elementaryGroup n B).subtype)

theorem mem_generated (f : B → ι → R) (hf : ∀ b, (f b : Germ ω R) = b.val)
    (x : EL (n := n) ω B) :
    coordinateMap ω B x ∈ Subgroup.closure
      (Set.range fun a : Root ω B n => (generator ω B f a : Germ ω (Matrix n n R)ˣ)) := by
  obtain ⟨x, hx⟩ := x
  unfold EL elementaryGroup at hx
  change unitGerm ω (specialize B.subtype x) ∈ _
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, b, rfl⟩ := hx
    rw [specialize_transvection, show B.subtype b = b.val from rfl, ← hf b, unitGerm_transvection]
    exact Subgroup.subset_closure ⟨(⟨(i, j), hij⟩, b), rfl⟩
  | one => simp
  | mul x y _ _ h₁ h₂ => rw [map_mul, map_mul]; exact Subgroup.mul_mem _ h₁ h₂
  | inv x _ h => rw [map_inv, map_inv]; exact Subgroup.inv_mem _ h

/-- Stagewise tests for all sufficiently short words on the available roots
yield the claimed exact tracial action of `EL(B)`. -/
def representation (dim : ι → ℕ) (T : GrowingLocalAction.Tests (G := (Matrix n n R)ˣ) ω dim)
    (f : B → ι → R) (hf : ∀ b, (f b : Germ ω R) = b.val)
    (L : WordLists (A := Root ω B n) ω dim T)
    (hL : L.generator = generator ω B f) :
    EL (n := n) ω B →* TracialUnitaryQuotient.GroupQuotient ω dim :=
  GermWordAction.representation ω dim T L (coordinateMap ω B) (by
    rw [hL]
    exact mem_generated ω B f hf)


def root (a : Root ω B n) : EL (n := n) ω B :=
  ⟨transvectionUnit a.1.val.1 a.1.val.2 a.1.property a.2,
    Subgroup.subset_closure ⟨_, _, a.1.property, a.2, rfl⟩⟩

theorem root_map (f : B → ι → R) (hf : ∀ b, (f b : Germ ω R) = b.val)
    (a : Root ω B n) :
    coordinateMap ω B (root ω B a) = (generator ω B f a : Germ ω (Matrix n n R)ˣ) := by
  change unitGerm ω
    (specialize B.subtype (transvectionUnit a.1.val.1 a.1.val.2 a.1.property a.2)) = _
  rw [specialize_transvection, show B.subtype a.2 = a.2.val from rfl, ← hf a.2,
    unitGerm_transvection]
  rfl

theorem representation_root (dim : ι → ℕ)
    (T : GrowingLocalAction.Tests (G := (Matrix n n R)ˣ) ω dim)
    (f : B → ι → R) (hf : ∀ b, (f b : Germ ω R) = b.val)
    (L : WordLists (A := Root ω B n) ω dim T) (hL : L.generator = generator ω B f)
    (a : Root ω B n) :
    representation ω B dim T f hf L hL (root ω B a) =
      TracialUnitaryQuotient.q ω dim (fun i => T.value i (generator ω B f a i)) := by
  apply GermWordAction.representation_apply_tested
  exact (root_map ω B f hf a).symm

end Papers.LowTotalDegree.BCSHalting.ElementaryGermAction
