module

public import Papers.LowTotalDegree.BCSHalting.PrecisionLambda
public import Papers.LowTotalDegree.BCSHalting.PrecisionPOneWords
public import Papers.LowTotalDegree.BCSHalting.PrecisionConjugationTests
public import Papers.LowTotalDegree.BCSHalting.PrecisionListBudget
import Mathlib.Tactic

/-! Assemble the finite growing lists of the §6 setup and the exact
minimum tolerance, without changing the four machine relations. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCompiler

open MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch MatrixSOSKazhdanInputs
open MatrixRationalSOSCandidate PrecisionCanonicalWords PrecisionGateLists
open PrecisionTransvectionLists
open PrecisionConjugationTests PrecisionPOneWords PrecisionLambda PrecisionListBudget
open HaltingGroupWitness (Word value value_append wordInverse value_wordInverse)
open FourRelatorCompiler (Generator)
open PrimitiveGaussianCodes (RatCode ratValue ofRat ratValue_ofRat)

abbrev POIndices (n : ℕ) := {ij : OffDiagonal (n + 3) // ij.val.2 ≠ 0}

def hGenerators (n : ℕ) : List (Word (HLetter n)) :=
  (Encodable.sortedUniv (HLetter n)).map fun s => [(s, false)]

def pOneGenerators (n : ℕ) : List (Word (POneLetter n)) :=
  (Encodable.sortedUniv (POneLetter n)).map fun s => [(s, false)]

def pOneRequests (n : ℕ) (B : List P) : List (Word (POneLetter (n + 1))) :=
  (Encodable.sortedUniv (POIndices (n + 1))).flatMap fun ij =>
    B.map (pOneWord n ij.val.property ij.property)

def pOneInP {n : ℕ} (w : Word (POneLetter n)) : Word (PLetter n) :=
  w.map fun s => (s.1.val, s.2)

theorem pOne_relabel (n : ℕ) (w : Word (POneLetter n)) :
    relabel (pLabel n) (pOneInP w) = relabel (pOneLabel n) w := by
  simp only [relabel, pOneInP, List.map_map]
  rfl

def bridgePOne (n : ℕ) (w : Word (POneLetter n)) : Word (Letter n) :=
  relabel (pOneLabel n) w ++ wordInverse (relabel (pLabel n) (canonicalP n (pOneInP w)))

theorem bridgePOne_true (n : ℕ) (w : Word (POneLetter n)) : actual n (bridgePOne n w) = 1 := by
  have he := congrArg Subtype.val (canonicalP_spec n (pOneInP w))
  change value (letter n (pLabel n)) (canonicalP n (pOneInP w)) =
    value (letter n (pLabel n)) (pOneInP w) at he
  have hh : value (letter n (pOneLabel n)) w = value (letter n (pLabel n)) (pOneInP w) := by
    rw [← value_relabel, ← value_relabel, pOne_relabel]
  simp only [bridgePOne, actual, value_append, value_wordInverse, value_relabel, he, hh,
    mul_inv_cancel]

def hRequests (n : ℕ) (L : List (Word (PLetter n))) : List (Word (HLetter n)) :=
  L.flatMap fun g => (Encodable.sortedUniv (HLetter n)).map (conjugateWord n g)

def killIndex (n : ℕ) : OffDiagonal (n + 3) :=
  ⟨(topThree n 0, topThree n 1), (topThree n).injective.ne (by decide)⟩

/-- Keep the existing kill word in the machine layout, and test its
equality with the representative used in every precision list. -/
def canonicalKill (n : ℕ) (p : RelatorExpr Generator) : Word (PLetter n) :=
  canonicalP n (elementaryWord n (killIndex n) (evaluate p))

def killBridge (n : ℕ) (p : RelatorExpr Generator) : Word (Letter n) :=
  killWord n p ++ wordInverse (relabel (pLabel n) (canonicalKill n p))

theorem killBridge_true (n : ℕ) (p : RelatorExpr Generator) : actual n (killBridge n p) = 1 := by
  have hpoly : algebraEquiv.symm (ExecutableFreePolynomial.value (evaluate p)) = p.polynomial := by
    apply algebraEquiv.injective
    rw [algebraEquiv.apply_symm_apply, polynomial_to_model, evaluate_exact]
  have he := congrArg Subtype.val (canonicalP_spec n (elementaryWord n (killIndex n) (evaluate p)))
  change value (pValue n) (canonicalKill n p) =
    value (pValue n) (elementaryWord n (killIndex n) (evaluate p)) at he
  unfold killBridge actual
  rw [value_append, value_wordInverse, value_relabel]
  change value (letterValue n (FreeAlgebra.ι (ZMod 2))) (killWord n p) *
    (value (pValue n) (canonicalKill n p))⁻¹ = 1
  rw [he, elementaryWord_value, value_killWord, hpoly, killIndex]
  exact mul_inv_cancel _

structure Setup (n : ℕ) where
  gates : List P
  depth : List P
  top : List (Word (PLetter (n + 1)))
  pOne : List (Word (POneLetter (n + 1)))
  h : List (Word (HLetter (n + 1)))
  directChecks : List (Word (Letter (n + 1)))

def setup (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator) : Setup n :=
  let D := gateValues f w
  let B := depthClosure D k
  let L := selected (n + 1) k B (lambdaWords (n + 1))
  let P₁ := pOneRequests n B
  let H := hRequests (n + 1) L
  let C₀ := ExecutableTrueIdentities.trueIdentities (n + 1) k
  let C₁ := multiplicationTests (n + 1) L
  let C₂ := conjugationTests (n + 1) L
  let C₃ := P₁.map (bridgePOne (n + 1))
  let C₄ := (List.ofFn f).map (killBridge (n + 1))
  ⟨D, B, L, P₁, H, C₀ ++ C₁ ++ C₂ ++ C₃ ++ C₄⟩

def count {n : ℕ} (s : Setup n) : ℕ :=
  1 + s.gates.length + s.depth.length + s.top.length + s.pOne.length + s.h.length +
    s.directChecks.length

theorem setup_checks_true (n k : ℕ) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) :
    ∀ r ∈ (setup n k f w).directChecks, actual (n + 1) r = 1 := by
  intro r hr
  simp only [setup, List.mem_append, List.mem_map] at hr
  rcases hr with (((h | h) | h) | ⟨s, _, rfl⟩) | ⟨p, _, rfl⟩
  · exact ((ExecutableTrueIdentities.mem_trueIdentities (n + 1) k r).mp h).2
  · exact multiplicationTests_true (n + 1) _ r h
  · exact conjugationTests_true (n + 1) _ r h
  · exact bridgePOne_true (n + 1) s
  · exact killBridge_true (n + 1) p

theorem canonicalKill_mem (n k : ℕ) (hk : 0 < k) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) (i : Fin 4) :
    canonicalKill (n + 1) (f i) ∈ (setup n k f w).top := by
  apply selected_products
  apply (products_spec _ _ _ _).mpr
  refine ⟨[elementaryWord (n + 1) (killIndex (n + 1)) (evaluate (f i))], ?_, ?_, by simp⟩
  · exact hk
  · intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact (elementaryWords_spec _ _ _).mpr ⟨killIndex (n + 1), evaluate (f i),
      equation_mem_B f w k i, rfl⟩

structure Bounds (n : ℕ) where
  Cₚ : RatCode
  Cₚ₁ : RatCode
  Cₕ : RatCode
  p : ∀ w, DisplacementBound (n + 1) (pLabel (n + 1)) (generators (n + 1)) w Cₚ
  pOne : ∀ w, DisplacementBound (n + 1) (pOneLabel (n + 1)) (pOneGenerators (n + 1)) w Cₚ₁
  h : ∀ w, DisplacementBound (n + 1) (hLabel (n + 1)) (hGenerators (n + 1)) w Cₕ

abbrev Run (n : ℕ) := List (Word (Letter n)) × ℚ

def runs {I : Type} [Encodable I] (n : ℕ) (label : I → Letter n)
    (S W : List (Word I)) (C β : RatCode) (hβ : 0 < ratValue β)
    (h : ∀ w, DisplacementBound n label S w C) : List (Run n) :=
  W.map fun w =>
    let r := MatrixSOSEffectiveCertificate.compile n label S w C β hβ (h w)
    (r.1.map (relabel label), ratValue r.2)

theorem runs_valid {I : Type} [Encodable I] (n : ℕ) (label : I → Letter n)
    (S W : List (Word I)) (C β : RatCode) (hβ : 0 < ratValue β)
    (h : ∀ w, DisplacementBound n label S w C) (r : Run n)
    (hr : r ∈ runs n label S W C β hβ h) :
    0 < r.2 ∧ ∀ w ∈ r.1, actual n w = 1 := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨MatrixSOSEffectiveCertificate.compile_positive n label S v C β hβ (h v), ?_⟩
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  have htrue := MatrixSOSEffectiveCertificate.compile_true n label S v C β hβ (h v) u hu
  simpa only [actual, value_relabel, denote, OneMemClass.coe_one] using congrArg Subtype.val htrue

def betaCode {n : ℕ} (k : ℕ) (s : Setup n) : RatCode := ofRat (slack k (count s))

theorem betaCode_pos {n k : ℕ} (hk : 0 < k) (s : Setup n) : 0 < ratValue (betaCode k s) := by
  rw [betaCode, ratValue_ofRat]
  exact slack_pos hk (count s)

def certificateRuns {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n) : List (Run (n + 1)) :=
  let β := betaCode k s
  let hp := betaCode_pos hk s
  runs (n + 1) (pLabel (n + 1)) (generators (n + 1)) s.top h.Cₚ β hp h.p ++
  runs (n + 1) (pOneLabel (n + 1)) (pOneGenerators (n + 1)) s.pOne h.Cₚ₁ β hp h.pOne ++
  runs (n + 1) (hLabel (n + 1)) (hGenerators (n + 1)) s.h h.Cₕ β hp h.h

theorem certificateRuns_valid {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n)
    (r : Run (n + 1)) (hr : r ∈ certificateRuns hk s h) :
    0 < r.2 ∧ ∀ w ∈ r.1, actual (n + 1) w = 1 := by
  simp only [certificateRuns, List.mem_append] at hr
  rcases hr with (hp | hp) | hp
  all_goals exact runs_valid _ _ _ _ _ _ _ _ _ hp

def output {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n) : Run (n + 1) :=
  let R := certificateRuns hk s h
  (s.directChecks ++ R.flatMap Prod.fst, tolerance k (count s) (R.map Prod.snd))

theorem output_positive {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n) :
    0 < (output hk s h).2 := by
  apply choose_tolerance hk
  intro b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  exact (certificateRuns_valid hk s h r hr).1

theorem output_le_run {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n)
    (r : Run (n + 1)) (hr : r ∈ certificateRuns hk s h) :
    (output hk s h).2 ≤ r.2 :=
  fold_min_le_member _ _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem output_checks_true (n k : ℕ) (hk : 0 < k) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) (h : Bounds n) :
    ∀ r ∈ (output hk (setup n k f w) h).1, actual (n + 1) r = 1 := by
  intro r hr
  rcases List.mem_append.mp hr with hd | hc
  · exact setup_checks_true n k f w r hd
  · obtain ⟨v, hv, hr'⟩ := List.mem_flatMap.mp hc
    exact (certificateRuns_valid hk (setup n k f w) h v hv).2 r hr'

end Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCompiler
