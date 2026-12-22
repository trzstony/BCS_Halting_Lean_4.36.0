module

public import Papers.LowTotalDegree.BCSHalting.RationalSOSWordSearch
public import Papers.LowTotalDegree.BCSHalting.MatrixGroupGeneration
public import Papers.LowTotalDegree.BCSHalting.ExecutableMatrixWord
import Mathlib.Tactic

/-! Apply the exact certificate search to any finite choice of letters of
the actual §6 matrix group, with equality by free-polynomial expansion. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixRationalSOSSearch

open GaussianRationalSOSResidual RationalSOSWordChecker RationalSOSWordSearch
open HaltingGroupWitness (Word value value_cons value_nil value_append wordInverse
  value_wordInverse)
open MatrixMachineWitness

variable {I : Type}

noncomputable def letter (n : ℕ) (label : I → Letter n) (i : I) : MatrixGroupGeneration.G n :=
  letterValue n (FreeAlgebra.ι (ZMod 2)) (label i)

noncomputable def group (n : ℕ) (label : I → Letter n) : Subgroup (MatrixGroupGeneration.G n) :=
  Subgroup.closure (Set.range (letter n label))

noncomputable def denote (n : ℕ) (label : I → Letter n) (w : Word I) : group n label :=
  ⟨value (letter n label) w, MatrixGroupGeneration.value_mem_closure (letter n label) w⟩

@[simp] theorem denote_nil (n : ℕ) (label : I → Letter n) : denote n label [] = 1 := rfl

@[simp] theorem denote_append (n : ℕ) (label : I → Letter n) (u v : Word I) :
    denote n label (u ++ v) = denote n label u * denote n label v :=
  Subtype.ext (value_append _ _ _)

@[simp] theorem denote_inverse (n : ℕ) (label : I → Letter n) (w : Word I) :
    denote n label (wordInverse w) = (denote n label w)⁻¹ := Subtype.ext (value_wordInverse _ _)

theorem denote_surjective (n : ℕ) (label : I → Letter n) :
    Function.Surjective (denote n label) := by
  rintro ⟨x, hx⟩
  suffices h : ∃ w : Word I, value (letter n label) w = x by
    obtain ⟨w, hw⟩ := h
    exact ⟨w, Subtype.ext hw⟩
  change x ∈ Subgroup.closure (Set.range (letter n label)) at hx
  induction hx using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨[(i, false)], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u ++ v, by simp [hu, hv]⟩
  | inv x _ hx =>
    obtain ⟨w, hw⟩ := hx
    exact ⟨wordInverse w, by rw [value_wordInverse, hw]⟩

def relabel {n : ℕ} (label : I → Letter n) (w : Word I) : Word (Letter n) :=
  w.map fun s => (label s.1, s.2)

theorem value_relabel (n : ℕ) (label : I → Letter n) (w : Word I) :
    value (letterValue n (FreeAlgebra.ι (ZMod 2))) (relabel label w) =
      value (letter n label) w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rcases s with ⟨i, b⟩
    simp only [relabel, List.map_cons, value_cons, letter] at ih ⊢
    rw [ih]

def eqWord (n : ℕ) (label : I → Letter n) (u v : Word I) : Bool :=
  ExecutableMatrixWord.trueWord n (relabel label (u ++ wordInverse v))

theorem eqWord_spec (n : ℕ) (label : I → Letter n) (u v : Word I) :
    eqWord n label u v = true ↔ denote n label u = denote n label v := by
  rw [eqWord, ExecutableMatrixWord.trueWord_iff, value_relabel,
    value_append, value_wordInverse, mul_inv_eq_one]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem exists_accepted_matrix (n : ℕ) (label : I → Letter n) (target : Poly (Word I))
    (ht : RationalSOS (interpret (denote n label) target)) :
    ∃ c, accepts (eqWord n label) List.append wordInverse target c = true :=
  exists_accepted (denote n label) (denote_surjective n label) (eqWord n label)
    List.append wordInverse (eqWord_spec n label) (denote_append n label)
    (denote_inverse n label) target ht

variable [Encodable I]

/-- Exhaustive rational certificate search using only raw finite data. -/
def search (n : ℕ) (label : I → Letter n) (target : Poly (Word I))
    (ht : RationalSOS (interpret (denote n label) target)) : Certificate (Word I) :=
  find (eqWord n label) List.append wordInverse target
    (exists_accepted_matrix n label target ht)

theorem search_spec (n : ℕ) (label : I → Letter n) (target : Poly (Word I))
    (ht : RationalSOS (interpret (denote n label) target)) :
    (∀ q ∈ search n label target ht, 0 ≤ PrimitiveGaussianCodes.ratValue q.1) ∧
      ((interpretCert (denote n label) (search n label target ht)).map term).sum =
        interpret (denote n label) target := by
  apply (accepts_spec (denote n label) (eqWord n label) List.append wordInverse
    (eqWord_spec n label) (denote_append n label) (denote_inverse n label) _ _).mp
  exact find_spec (eqWord n label) List.append wordInverse target
    (exists_accepted_matrix n label target ht)

end Papers.LowTotalDegree.BCSHalting.MatrixRationalSOSSearch
