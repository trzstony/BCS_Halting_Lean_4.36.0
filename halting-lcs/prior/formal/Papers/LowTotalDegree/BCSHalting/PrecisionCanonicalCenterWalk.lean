module
public import Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalGenerators
public import Papers.LowTotalDegree.BCSHalting.PrecisionExpandedCenter
import Mathlib.Tactic

/-! Replacing each fixed P-generator with its compiler-table name preserves
the exact lazy center walk, even before the measurements are involutory. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalCenterWalk
open Matrix Filter Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionCanonicalGenerators PrecisionTransvectionLists PrecisionTableAction
open PrecisionPolarAction PrecisionWorstWords PrecisionTripleBudget PrecisionFiniteCompiler
open CenterMarkovWalk CenterMarkovNormalized CenterSignRounding
open MatrixRationalSOSSearch
open FourRelatorCompiler (Generator)
open scoped BigOperators Matrix.Norms.Frobenius

abbrev GenIndex (n : ℕ) := Fin (generators (n + 1)).length

variable {ι m J : Type} [Fintype m] [DecidableEq m] [Fintype J] [DecidableEq J]
variable (n : ℕ) (k : ι → ℕ)
  (f : ι → Fin 4 → RelatorExpr Generator) (v : ι → RelatorExpr Generator)

def genToken (i : ι) (j : GenIndex n) : Token n f v k i :=
  ⟨canonicalP (n + 1) ((generators (n + 1)).get j), by
    apply List.mem_map.mpr
    exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.get_mem ..)), rfl⟩⟩

def canonicalMeasured (U : Letter (n + 1) → unitary (Matrix m m ℂ))
    (i : ι) (j : GenIndex n) : unitary (Matrix m m ℂ) :=
  measured n U (genToken n k f v i j).val

set_option maxHeartbeats 800000 in
-- Each generator is indexed by the actual compiler's finite word list.
theorem canonicalMeasured_eq_or_star (U : Letter (n + 1) → unitary (Matrix m m ℂ))
    (i : ι) (j : GenIndex n) :
    canonicalMeasured n k f v U i j = generatorMeasured U j ∨
      canonicalMeasured n k f v U i j = star (generatorMeasured U j) := by
  have hj : (generators (n + 1)).get j ∈ generators (n + 1) := List.get_mem ..
  obtain ⟨s, _, hs⟩ := List.mem_map.mp hj
  obtain ⟨b, hb⟩ := canonical_generator (n + 1) s
  have hname : (genToken n k f v i j).val = [(s, b)] := by
    change canonicalP (n + 1) ((generators (n + 1)).get j) = _
    rwa [← hs]
  unfold canonicalMeasured generatorMeasured
  rw [hname, ← hs]
  cases b
  · exact Or.inl rfl
  · exact Or.inr (by
      simp only [measured, relabel, List.map_cons, List.map_nil, HaltingGroupWitness.value_cons,
        HaltingGroupWitness.value_nil, Bool.false_eq_true, ite_true, ite_false, mul_one,
        Unitary.star_eq_inv])

theorem canonical_weight_eq (A : Atoms J m)
    (U : Letter (n + 1) → unitary (Matrix m m ℂ)) (i : ι) :
    w A (canonicalMeasured n k f v U i) = w A (generatorMeasured U) := by
  have hW (x y : J) :
      reversibleWeight A (canonicalMeasured n k f v U i) x y =
        reversibleWeight A (generatorMeasured U) x y := by
    unfold reversibleWeight
    apply Finset.expect_congr rfl
    intro j _
    rcases canonicalMeasured_eq_or_star n k f v U i j with h | h
    · rw [h]
    · rw [h, star_star, add_comm]
  have hW' := funext fun x => funext fun y => hW x y
  unfold w
  rw [hW']


open TracialMatrixQuotient TracialQuotientAction CornerBasisTransfer CornerCoordinateMatrix
open CenterMarkovBoundary CornerWordTransport TracialPolarErgodic
open WeightedAlmostErgodic WeightedCutBoundary
open WeightedCutIteration WeightedCutGlobal WeightedExpansionMasks
open scoped Topology

instance genIndexNonempty (n : ℕ) : Nonempty (GenIndex n) := by
  let s : PLetter (n + 1) := (⟨(0, 1), by
    intro h
    have hv := congrArg Fin.val h
    simp at hv⟩, 0)
  have hm : [(s, false)] ∈ generators (n + 1) := by
    unfold generators
    exact List.mem_map.mpr ⟨s, by simp, rfl⟩
  obtain ⟨j, _⟩ := List.mem_iff_get.mp hm
  exact ⟨j⟩

variable {N : ι → ℕ} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Nonempty (Fin (N i))]
local notation "D" i => Matrix (Fin (N i)) (Fin (N i)) ℂ

/-- The detected corner action is ergodic on supported real center contractions
once its actual canonical P-generators fix the contraction. -/
theorem selected_fixed_center_scalar (Ω : Ultrafilter ι)
    (A : ∀ i, Atoms (X i) (Fin (N i)))
    (U : ∀ i, Letter (n + 1) → unitary (D i)) (s : ∀ i, X i → Bool)
    (C : ∀ i, CornerCoordinates (cutProj (A i) (s i)))
    (V : ∀ i, Token n f v k i → CornerUnitary (cutProj (A i) (s i)))
    (hB : ∀ i, 0 < (cutProj (A i) (s i)).trace.re)
    (p : ι → ℝ) (hp : Tendsto p Ω (𝓝 0))
    (hpU : ∀ i a, ‖((measured n (U i) a.val : unitary (D i)) : D i) *
      cutProj (A i) (s i) - (V i a).val‖ / Real.sqrt (cutProj (A i) (s i)).trace.re ≤ p i)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in (Ω : Filter ι), Expands (μ (A i)) (fun T =>
      boundary (w (A i) (generatorMeasured (U i))) (cutBits T)) c
      (univ.filter (fun j => s i j = true)))
    (hExit : Tendsto (fun i => boundary (w (A i) (generatorMeasured (U i))) (s i) /
      cutMass (μ (A i)) (s i)) Ω (𝓝 0))
    (a : ∀ i, X i → ℝ) (ha : ∀ i j, |a i j| ≤ 1)
    (hs : ∀ i j, s i j = false → a i j = 0)
    (Z : BSeq (fun i => rank (C i)))
    (hZ : ∀ i, Z.val i = coords (C i) (form (A i) (a i)))
    (hfixed : ∀ j : GenIndex n,
      inner (embedUnits (fun i => rank (C i)) Ω
        (TracialUnitaryQuotient.q (Ω : Filter ι) (fun i => rank (C i))
          (fun i => cornerUnitary (C i) (V i (genToken n k f v i j)))))
        (TracialMatrixQuotient.q (fun i => rank (C i)) Ω Z) =
      TracialMatrixQuotient.q (fun i => rank (C i)) Ω Z) :
    ∃ r : ℝ, ∃ hr : |r| ≤ 1,
      TracialMatrixQuotient.q (fun i => rank (C i)) Ω Z =
      TracialMatrixQuotient.q (fun i => rank (C i)) Ω (scalarSeq _ (fun _ => r) (fun _ => hr)) := by
  let B (i : ι) := univ.filter (fun j => s i j = true)
  have hmask (i : ι) : cutBits (B i) = s i := bits_filter _
  have hpair (i : ι) (j : X i) : j ∉ B i → s i j = false := by
    simp only [B, mem_filter, mem_univ, true_and]
    cases s i j <;> simp
  let T (i : ι) (j : GenIndex n) := canonicalMeasured n k f v (U i) i j
  have hW (i : ι) : w (A i) (T i) = w (A i) (generatorMeasured (U i)) :=
    canonical_weight_eq n k f v (A i) (U i) i
  have hmask' : (fun i => cutBits (B i)) = s := funext hmask
  -- The scalarity predicate depends on the corner rank, so use equality induction
  -- on our independent mask family rather than casts in each coordinate operation.
  have main (s' : ∀ i, X i → Bool) (hs' : s' = fun i => cutBits (B i))
      (C' : ∀ i, CornerCoordinates (cutProj (A i) (s' i)))
      (V' : ∀ i, Token n f v k i → CornerUnitary (cutProj (A i) (s' i)))
      (hB' : ∀ i, 0 < (cutProj (A i) (s' i)).trace.re)
      (hpU' : ∀ i j, ‖(T i j : D i) * cutProj (A i) (s' i)
          - (V' i (genToken n k f v i j)).val‖ /
        Real.sqrt (cutProj (A i) (s' i)).trace.re ≤ p i)
      (he' : Tendsto (fun i => boundary (w (A i) (T i)) (s' i) /
        cutMass (μ (A i)) (s' i)) Ω (𝓝 0))
      (Z' : BSeq (fun i => rank (C' i)))
      (hZ' : ∀ i, Z'.val i = coords (C' i) (form (A i) (a i)))
      (hF' : ∀ j : GenIndex n,
        inner (embedUnits (fun i => rank (C' i)) Ω
          (TracialUnitaryQuotient.q (Ω : Filter ι) (fun i => rank (C' i))
            (fun i => cornerUnitary (C' i) (V' i (genToken n k f v i j)))))
          (TracialMatrixQuotient.q (fun i => rank (C' i)) Ω Z') =
        TracialMatrixQuotient.q (fun i => rank (C' i)) Ω Z') :
      ∃ r : ℝ, ∃ hr : |r| ≤ 1,
        TracialMatrixQuotient.q (fun i => rank (C' i)) Ω Z' =
        TracialMatrixQuotient.q (fun i => rank (C' i)) Ω
          (scalarSeq _ (fun _ => r) (fun _ => hr)) := by
    subst s'
    exact fixed_center_scalar Ω A T B a C' (fun i j => V' i (genToken n k f v i j))
      Z' hZ' hB' ha (fun i j hj => hs i j (hpair i j hj)) hc
      (hex.mono fun i hi => by rwa [hW]) he' p hp hpU' hF'
  exact main s hmask'.symm C V hB (fun i j => hpU i (genToken n k f v i j))
    (by simpa only [hW] using hExit) Z hZ hfixed

end Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalCenterWalk
