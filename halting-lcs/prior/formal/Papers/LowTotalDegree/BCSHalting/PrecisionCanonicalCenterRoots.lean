module
public import Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalCenterWalk
import Mathlib.Tactic

/-! Identify the finite table generators with the exact constant
root elements of the selected elementary-group action. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalCenterRoots
open Filter Matrix MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open PrecisionCircuitAction PrecisionGermGates PrecisionCanonicalCenterWalk
open PrecisionTableAction PrecisionCanonicalGenerators PrecisionTransvectionLists
open HaltingGroupWitness (value)
open FourRelatorCompiler (Generator)
open scoped Topology Matrix.Norms.Frobenius

variable {ι : Type} (n : ℕ) (l : Filter ι) (k d : ι → ℕ)
  (f : ι → Fin 4 → RelatorExpr Generator) (v : ι → RelatorExpr Generator)

def constantRoot (s : PLetter (n + 1)) : R l (n + 1) f v :=
  (s.1, ⟨(fun _ : ι => coeff (FreeAlgebra.ι (ZMod 2)) s.2),
    constant_mem f v l _⟩)

theorem constant_root_matches_table
    (g : S l f v → ι → A) (hg : ∀ a, (g a : Germ l A) = a.val)
    (V : ∀ i, Token n f v k i → unitary (Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (j : GenIndex n) :
    ∃ s : PLetter (n + 1),
      TracialUnitaryQuotient.q l d
        (fun i => read n f v k d V i
          (ElementaryGermAction.generator l (S l f v) g (constantRoot n l f v s) i)) =
      TracialUnitaryQuotient.q l d (fun i => V i (genToken n k f v i j)) := by
  have hj : (generators (n + 1)).get j ∈ generators (n + 1) := List.get_mem ..
  obtain ⟨s, _, hs⟩ := List.mem_map.mp hj
  refine ⟨s, (TracialUnitaryQuotient.q_eq_iff l d _ _).2 ?_⟩
  have hh : (g (constantRoot n l f v s).2) =ᶠ[l]
      (fun _ => coeff (FreeAlgebra.ι (ZMod 2)) s.2) := by
    exact Germ.coe_eq.mp (hg (constantRoot n l f v s).2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hh] with i hi
  have hval :
      value (pValue (n + 1)) (genToken n k f v i j).val =
      topEmbed (n + 1) (ElementaryGermAction.generator
        l (S l f v) g (constantRoot n l f v s) i) := by
    have hname := congrArg Subtype.val (canonicalP_spec (n + 1) [(s, false)])
    change value (pValue (n + 1)) (canonicalP (n + 1) [(s, false)]) =
      value (pValue (n + 1)) [(s, false)] at hname
    rw [show (genToken n k f v i j).val = canonicalP (n + 1) [(s, false)] by
      change canonicalP (n + 1) ((generators (n + 1)).get j) = _; rw [← hs], hname]
    simp only [HaltingGroupWitness.value_cons, HaltingGroupWitness.value_nil, Bool.false_eq_true,
      ite_false, mul_one]
    change pValue (n + 1) s = topEmbed (n + 1)
      (FiniteMatrixSpecialization.transvectionUnit s.1.val.1 s.1.val.2 s.1.property
        (g (constantRoot n l f v s).2 i))
    rw [hi, topEmbed_single]
    rfl
  change (0 : ℝ) = SlofstraSixRows.hsDistance
    (read n f v k d V i (ElementaryGermAction.generator
      l (S l f v) g (constantRoot n l f v s) i)) (V i (genToken n k f v i j))
  rw [read_of_word n f v k d V i _ _ hval, TracialUnitaryQuotient.distance_self]


open TracialMatrixQuotient TracialQuotientAction

theorem fixes_table_of_fixes_roots
    (g : S l f v → ι → A) (hg : ∀ a, (g a : Germ l A) = a.val)
    (V : ∀ i, Token n f v k i → unitary (Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (ρ : ElementaryGermAction.EL (n := Fin (n + 1 + 3)) l (S l f v) →*
      TracialUnitaryQuotient.GroupQuotient l d)
    (hρ : ∀ a : R l (n + 1) f v,
      ρ (ElementaryGermAction.root l (S l f v) a) = TracialUnitaryQuotient.q l d
        (fun i => read n f v k d V i (ElementaryGermAction.generator l (S l f v) g a i)))
    (Z : RingQuotient d l)
    (hfixed : ∀ s : PLetter (n + 1),
      inner (embedUnits d l (ρ (ElementaryGermAction.root l (S l f v)
        (constantRoot n l f v s)))) Z = Z) (j : GenIndex n) :
    inner (embedUnits d l (TracialUnitaryQuotient.q l d
      (fun i => V i (genToken n k f v i j)))) Z = Z := by
  obtain ⟨s, h⟩ := constant_root_matches_table n l k d f v g hg V j
  rw [← h, ← hρ]
  exact hfixed s

end Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalCenterRoots
