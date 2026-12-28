import NativeQuadraticAnalyticTable
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendTraceGerm

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace HaltingLCS.QuadraticSelected
open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable
open HaltingLCS.DetectingSupport HaltingLCS.LiteralTests
open SlofstraSixRows (hsDistance)
open scoped BigOperators

def relationVector {A : Type} (rels : List (RelatorExpr A))
    (hrel : ∀ p ∈ rels, degree p ≤ 2) (p : {p // p ∈ rels}) :
    NativeQuadraticAnalytic.V1 A :=
  ⟨wordEval p.val, coefficients_mono (hrel p.val p.property) (wordEval_mem p.val)⟩

def relationSpace {A : Type} (rels : List (RelatorExpr A))
    (hrel : ∀ p ∈ rels, degree p ≤ 2) : NativeQuadraticAnalytic.Rel A :=
  Submodule.span (ZMod 2) (Set.range (relationVector rels hrel))

/-- A finite alphabet with actual degree-two defining polynomials and
chosen bases for their span and both coefficient spaces. The marker is
kept separately, so no change of bases can change its meaning. -/
structure Spec where
  A : Type
  finiteA : Finite A
  rels : List (RelatorExpr A)
  hrel : ∀ p ∈ rels, degree p ≤ 2
  bases : NativeQuadraticAnalytic.Bases A (relationSpace rels hrel)

instance (T : Spec) : Finite T.A := T.finiteA
abbrev V1 (T : Spec) := NativeQuadraticAnalytic.V1 T.A
abbrev V2 (T : Spec) := NativeQuadraticAnalytic.V2 T.A
abbrev Rel (T : Spec) := relationSpace T.rels T.hrel
abbrev Mark (T : Spec) := {p : RelatorExpr T.A // degree p ≤ 2}

def literalMarker {T : Spec} (m : Mark T) : V1 T :=
  ⟨wordEval m.val, coefficients_mono m.property (wordEval_mem m.val)⟩
def literalRelatorVector (T : Spec) := relationVector T.rels T.hrel
def literalRelatorSpan (T : Spec) := relationSpace T.rels T.hrel
def firstBasis (T : Spec) := T.bases.first
def relBasis (T : Spec) := T.bases.rel
abbrev firstLaw (T : Spec) := NativeQuadraticAnalytic.law₁ T.bases
abbrev relLaw (T : Spec) := NativeQuadraticAnalytic.lawR T.bases
abbrev secondLaw (T : Spec) := NativeQuadraticAnalytic.secondRun T.bases
theorem secondLaw_detecting (T : Spec) : Detecting (1/16) (secondLaw T) :=
  NativeQuadraticAnalytic.coeff₂_detects T.bases

def firstCoeff (T : Spec) := NativeQuadraticAnalytic.coeff₁ T.bases
def relCoeff (T : Spec) := NativeQuadraticAnalytic.coeffR T.bases
def secondCoeff (T : Spec) := NativeQuadraticAnalytic.coeff₂ T.bases

abbrev ActualSeed (T : Spec) (r : ℕ) (hr : 4 < r) := NativeQuadraticAnalytic.Trial T.bases r hr
abbrev Names (T : Spec) (r : ℕ) (hr : 4 < r) := NativeQuadraticAnalytic.RawName (A := T.A) r hr

def wordFor (T : Spec) (r : ℕ) (hr : 4 < r) (s : ActualSeed T r hr) : Word (Names T r hr) :=
  NativeQuadraticAnalytic.word T.bases r hr s
theorem actualWords_length (T : Spec) (r : ℕ) (hr : 4 < r) (f : Family)
    (a : Seeds r hr (relLaw T).Seed (firstLaw T).Seed ((firstLaw T).Seed × (firstLaw T).Seed) f) :
    (wordFor T r hr ⟨f,a⟩).length ≤ 5 := NativeQuadraticAnalytic.word_length T.bases r hr ⟨f,a⟩

/-- After additive rounding only the table values and exact additive
root representations are needed. No proof-only names are used below. -/
abbrev JN (_T : Spec) (r : ℕ) (_hr : 4 < r) (_m : Mark _T) := Table r
abbrev PairRepr {D : Type} [Fintype D] [DecidableEq D] (T : Spec) (r : ℕ) (hr : 4 < r) :=
  NativeQuadraticAnalytic.PairRepr (D := D) T.A r hr
def rootValue {D : Type} [Fintype D] [DecidableEq D] (T : Spec) (r : ℕ) (hr : 4 < r)
    (π : PairRepr (D := D) T r hr) (q : Root r hr) (a : V2 T) :=
  NativeQuadraticAnalytic.rootValue T.A r hr π q a
theorem rootValue_add {D : Type} [Fintype D] [DecidableEq D] (T : Spec) (r : ℕ) (hr : 4 < r)
    (π : PairRepr (D := D) T r hr) (q : Root r hr) (a b : V2 T) :
    rootValue T r hr π q (a+b) = rootValue T r hr π q a * rootValue T r hr π q b :=
  NativeQuadraticAnalytic.rootValue_add T.A r hr π q a b
theorem rootValue_zero {D : Type} [Fintype D] [DecidableEq D] (T : Spec) (r : ℕ) (hr : 4 < r)
    (π : PairRepr (D := D) T r hr) (q : Root r hr) :
    rootValue T r hr π q 0 = 1 := (π q).map_one

def firstInclude (T : Spec) : V1 T →ₗ[ZMod 2] V2 T := NativeQuadraticAnalytic.firstInclude T.A
def relInclude (T : Spec) : Rel T →ₗ[ZMod 2] V2 T := NativeQuadraticAnalytic.relInclude T.A (Rel T)
def firstUnit (T : Spec) : V1 T := NativeQuadraticAnalytic.firstUnit T.A
theorem firstUnit_ne_zero (T : Spec) : firstUnit T ≠ 0 := by
  intro he
  have h : (1 : BinaryAlgebra T.A) = 0 := congrArg (fun x : V1 T => x.val) he
  exact one_ne_zero h
theorem firstUnit_product_left (T : Spec) (a : V1 T) :
    coefficientProduct 2 2 (firstUnit T) a = firstInclude T a := by
  apply Subtype.ext
  change 1 * a.val = a.val
  exact one_mul _
theorem firstUnit_product_right (T : Spec) (a : V1 T) :
    coefficientProduct 2 2 a (firstUnit T) = firstInclude T a := by
  apply Subtype.ext
  change a.val * 1 = a.val
  exact mul_one _

def markerPair (r : ℕ) (hr : 4 < r) : Root r hr :=
  ⟨(i0 r hr, .inr (.inr ())), by
    refine ⟨by simp [i0], ?_⟩
    change 0 ≤ 2
    decide⟩

def markerWord (T : Spec) (r : ℕ) (hr : 4 < r) (mark : Mark T) : Word (Names T r hr) :=
  relWord (markerPair r hr).val.1 (markerPair r hr).val.2 (markerPair r hr).property (literalMarker mark).val

variable (T : Spec) (r : ℕ) (hr : 4 < r) (mark : Mark T)
variable {D : Type} [Fintype D] [DecidableEq D]
variable (U : JN T r hr mark → unitary (Matrix D D ℂ)) (π : PairRepr (D := D) T r hr)
def binaryVal (g : Table r) := U g
def decodedName : Names T r hr → unitary (Matrix D D ℂ) :=
  NativeQuadraticAnalytic.decodedName T.A r hr U π
theorem decodedName_root (q : Root r hr) (a : V2 T) :
    decodedName T r hr mark U π (.root q.val.1 q.val.2 q.property a.val) = rootValue T r hr π q a :=
  NativeQuadraticAnalytic.decodedName_root T.A r hr U π q a
def rootDefect (s : ActualSeed T r hr) : ℝ :=
  hsDistance (value (decodedName T r hr mark U π) (wordFor T r hr s)) 1 ^ 2
def rootMean : ℝ := ∑ s, (seedWeight r hr _ _ _ s : ℝ) * rootDefect T r hr mark U π s

def replacedMarker : unitary (Matrix D D ℂ) :=
  rootValue T r hr π (markerPair r hr) (firstInclude T (literalMarker mark))

theorem decoded_marker_value :
    value (decodedName T r hr mark U π) (markerWord T r hr mark) = replacedMarker T r hr mark π := by
  unfold markerWord relWord letter
  rw [value_cons]
  simp only [Bool.false_eq_true, ite_false, value, HaltingConjugacyWords.eval,
    List.map_nil, List.prod_nil, mul_one, replacedMarker]
  exact decodedName_root T r hr mark U π (markerPair r hr) (firstInclude T (literalMarker mark))

def commBudget : ℝ := (5 * Fintype.card (Compat r hr) : ℝ) * rootMean T r hr mark U π
def multBudget : ℝ := (5 * Fintype.card (Chain r hr) : ℝ) * rootMean T r hr mark U π
def tableBudget : ℝ := (5 * Fintype.card (TablePattern r) : ℝ) * rootMean T r hr mark U π
def permBudget : ℝ := (5 * Fintype.card (Permutations r × Root r hr) : ℝ) * rootMean T r hr mark U π

theorem table_defect_side (g h : Table r) :
    rootDefect T r hr mark U π ⟨.table,.inl (g,h)⟩ =
      hsDistance (U (g*h)) (U g * U h) ^ 2 :=
  NativeQuadraticAnalytic.table_defect_side T.A (Rel T) r hr U π T.bases g h

theorem top_identification_defect (p : TopPair r) :
    rootDefect T r hr mark U π ⟨.table,.inr p⟩ =
      hsDistance (U (Matrix.SpecialLinearGroup.transvection p.property 1))
        (rootValue T r hr π ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩
          (firstInclude T (firstUnit T))) ^ 2 :=
  NativeQuadraticAnalytic.top_identification_defect T.A (Rel T) r hr U π T.bases p

theorem table_pattern_sq (p : TablePattern r) :
    rootDefect T r hr mark U π ⟨.table,p⟩ ≤ tableBudget T r hr mark U π :=
  NativeQuadraticAnalytic.table_pattern_sq T.A (Rel T) r hr U π T.bases p

def permutationDefect (σ : Permutations r) (q : Root r hr) (a : V1 T) : ℝ :=
  NativeQuadraticAnalytic.permutationDefect T.A r hr U π σ q a

variable [Nonempty D]
theorem full_comm_sq (q : Compat r hr) (a b : V2 T) :
    hsDistance (rootValue T r hr π q.val.1 a * rootValue T r hr π q.val.2 b)
      (rootValue T r hr π q.val.2 b * rootValue T r hr π q.val.1 a) ^ 2 ≤
      256 * commBudget T r hr mark U π :=
  NativeQuadraticAnalytic.full_comm_sq T.A (Rel T) r hr U π T.bases q a b

abbrev chainLeft := NativeQuadraticAnalytic.chainLeft
abbrev chainRight := NativeQuadraticAnalytic.chainRight
abbrev chainOut := NativeQuadraticAnalytic.chainOut
abbrev relPair := NativeQuadraticAnalytic.relPair
abbrev relabelRoot := NativeQuadraticAnalytic.relabelRoot

theorem full_mul_sq (q : Chain r hr) (a b : V1 T) :
    hsDistance (rootValue T r hr π (chainLeft r hr q) (firstInclude T a) *
      rootValue T r hr π (chainRight r hr q) (firstInclude T b))
      (rootValue T r hr π (chainOut r hr q) (coefficientProduct 2 2 a b) *
        rootValue T r hr π (chainRight r hr q) (firstInclude T b) *
        rootValue T r hr π (chainLeft r hr q) (firstInclude T a)) ^ 2 ≤
      16 * multBudget T r hr mark U π + 25 * (8 * Real.sqrt (256 * commBudget T r hr mark U π)) :=
  NativeQuadraticAnalytic.full_mul_sq T.A (Rel T) r hr U π T.bases q a b

theorem full_rel_sq (a : Rel T) :
    hsDistance (rootValue T r hr π (relPair r hr) (relInclude T a)) 1 ^ 2 ≤
      20 * rootMean T r hr mark U π :=
  NativeQuadraticAnalytic.full_rel_sq T.A (Rel T) r hr U π T.bases a

theorem perm_uniform_sq (σ : Permutations r) (q : Root r hr) (a : V1 T) :
    permutationDefect T r hr mark U π σ q a ^ 2 ≤ 4 * permBudget T r hr mark U π :=
  NativeQuadraticAnalytic.perm_uniform_sq T.A (Rel T) r hr U π T.bases σ q a

end HaltingLCS.QuadraticSelected
#print axioms HaltingLCS.QuadraticSelected.full_comm_sq
#print axioms HaltingLCS.QuadraticSelected.full_mul_sq
#print axioms HaltingLCS.QuadraticSelected.full_rel_sq
