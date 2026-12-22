module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitDraw
public import Papers.LowTotalDegree.ProjectionPCPNodeReadout
import Mathlib.Tactic

/-! Clause equations on four distinct punctured masks of one actual
Alice curve question. Three masks are the node evaluations and the
fourth is the single shared auxiliary coordinate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitClauses

open Finset Polynomial
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFieldBitCoefficients ProjectionPCPFieldBitDual ProjectionPCPFieldBitDraw
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting RecoveryPuncturedDesign

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
  {m ℓ q s k : ℕ}

variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)

abbrev clauseName (j : Fin ℓ) (r₀ : Fin m → F) (t : F) (r : Fin s → F[X]) : Name F m ℓ s :=
  .inl (.inr (.inr (j, r₀), t, r))

def boolBit (b : Bool) : Bit := if b then 1 else 0

def readBit (read : F →ₗ[Bit] Bit) (x : F) : Bool := decide (read x = 1)

theorem false_bit_zero (v : Bit) (b : Bool) : v + boolBit b = 0 ↔ decide (v = 1) = b := by
  fin_cases v <;> cases b <;> decide +kernel

variable (read : F →ₗ[Bit] Bit)

def nodeForm (i : Fin 3) : (Index (4 * s) k (Fin 1) → Bit) →ₗ[Bit] Bit :=
  read.comp (fieldEval basis (C.innerNodes i.succ))

def witnessForm : (Index (4 * s) k (Fin 1) → Bit) →ₗ[Bit] Bit where
  toFun a := a (.inr 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype F] [DecidableEq F] in
private theorem read_algebra (hRead : read 1 = 1) (v : Bit) :
    read (algebraMap Bit F v) = v := by
  rw [← mul_one (algebraMap Bit F v), ← Algebra.smul_def, map_smul, hRead, smul_eq_mul, mul_one]

omit [Fintype F] [DecidableEq F] in
theorem independent_clauses (hs : 0 < s) (hRead : read 1 = 1)
    (y : Fin 3 → Bit) (w : Bit) :
    ∃ a : Index (4 * s) k (Fin 1) → Bit,
      (∀ i, nodeForm (s := s) basis C read i a = y i) ∧ witnessForm a = w := by
  classical
  let nodes (i : Fin 3) := C.innerNodes i.succ
  have ht : Function.Injective nodes :=
    fun _ _ he => Fin.succ_inj.mp (C.innerInjective he)
  let values (i : Fin 3) := algebraMap Bit F (y i)
  let P := Lagrange.interpolate univ nodes values
  have hp : P.natDegree ≤ 2 := by
    apply Polynomial.natDegree_le_of_degree_le
    simpa only [card_univ, Fintype.card_fin] using
      (Lagrange.degree_interpolate_le (s := (univ : Finset (Fin 3))) values ht.injOn)
  have hD : P.natDegree ≤ 4 * s := by omega
  refine ⟨encodePolynomial basis P (fun _ => w), ?_, rfl⟩
  intro i
  change read (fieldEval basis (nodes i) (encodePolynomial basis P (fun _ => w))) = _
  rw [fieldEval_eq, polynomial_encode _ _ _ hD,
    show P.eval (nodes i) = values i from
      Lagrange.eval_interpolate_at_node _ ht.injOn (mem_univ i)]
  exact read_algebra read hRead (y i)

def literalMask (hs : 0 < s) (hRead : read 1 = 1) (i : Fin 3) :
    Point (Index (4 * s) k (Fin 1)) Bit :=
  ⟨formMask (nodeForm basis C read i), by
    obtain ⟨a, ha, _⟩ := independent_clauses basis C read hs hRead (fun _ => 1) 0
    exact formMask_ne_zero _ a (ha i)⟩

def witnessMask (s k : ℕ) : Point (Index (4 * s) k (Fin 1)) Bit :=
  ⟨formMask witnessForm, formMask_ne_zero _ (fun _ => 1) rfl⟩

omit [Fintype F] [DecidableEq F] in
theorem literalMask_distinct (hs : 0 < s) (hRead : read 1 = 1) {i j : Fin 3} (hij : i ≠ j) :
    literalMask basis C read hs hRead i ≠ literalMask basis C read hs hRead j := by
  intro h
  obtain ⟨a, ha, _⟩ := independent_clauses basis C read hs hRead (fun l => if l = i then 1 else 0) 0
  have h' : nodeForm (s := s) basis C read i a ≠ nodeForm (s := s) basis C read j a := by
    rw [ha i, ha j, ite_eq_left rfl, ite_eq_right hij.symm]
    exact one_ne_zero
  exact formMask_ne_of_eval_ne _ _ a h' (congrArg Subtype.val h)

omit [Fintype F] [DecidableEq F] in
theorem literalMask_ne_witness (hs : 0 < s) (hRead : read 1 = 1) (i : Fin 3) :
    literalMask basis C read hs hRead i ≠ witnessMask s k := by
  intro h
  obtain ⟨a, ha, hw⟩ := independent_clauses basis C read hs hRead (fun _ => 0) 1
  have h' : nodeForm (s := s) basis C read i a ≠ witnessForm a := by
    rw [ha i, hw]
    exact zero_ne_one
  exact formMask_ne_of_eval_ne _ _ a h' (congrArg Subtype.val h)

variable (hs : 0 < s) (hRead : read 1 = 1)
  (j : Fin ℓ) (r₀ : Fin m → F) (t : F) (r : Fin s → F[X])

def literalPosition (i : Fin 3) : Coordinate (Width k : Name F m ℓ s → Type) :=
  ⟨clauseName j r₀ t r, literalMask basis C read hs hRead i⟩

def witnessPosition : Coordinate (Width k : Name F m ℓ s → Type) :=
  ⟨clauseName j r₀ t r, witnessMask s k⟩

theorem literalPosition_distinct {i i' : Fin 3} (h : i ≠ i') :
    literalPosition basis C read hs hRead j r₀ t r i ≠
      literalPosition basis C read hs hRead j r₀ t r i' := by
  intro he
  apply literalMask_distinct basis C read hs hRead h
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

theorem literalPosition_ne_witness (i : Fin 3) :
    literalPosition basis C read hs hRead j r₀ t r i ≠ witnessPosition (k := k) j r₀ t r := by
  intro he
  apply literalMask_ne_witness basis C read hs hRead i
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

def productConstraint (sign : Fin 3 → Bool) : Constraint (Width k : Name F m ℓ s → Type) where
  kind := .product (boolBit (sign 0)) (boolBit (sign 1))
  position := ⟨![literalPosition basis C read hs hRead j r₀ t r 0,
    literalPosition basis C read hs hRead j r₀ t r 1, witnessPosition j r₀ t r], by
    have h₁ := literalPosition_distinct basis C read hs hRead j r₀ t r
      (show (0 : Fin 3) ≠ 1 by decide)
    have h₂ := literalPosition_ne_witness basis C read hs hRead j r₀ t r 0
    have h₃ := literalPosition_ne_witness basis C read hs hRead j r₀ t r 1
    intro i u h
    fin_cases i <;> fin_cases u <;> simp_all⟩

def zeroConstraint (sign : Fin 3 → Bool) : Constraint (Width k : Name F m ℓ s → Type) where
  kind := .zero (boolBit (sign 2))
  position := ⟨![witnessPosition j r₀ t r,
    literalPosition basis C read hs hRead j r₀ t r 2], by
    have he := literalPosition_ne_witness basis C read hs hRead j r₀ t r 2
    intro i u h
    fin_cases i <;> fin_cases u <;> simp_all⟩

theorem clause_equations_match (sign : Fin ℓ → Fin 3 → Bool) (P : F[X]) :
    clauseOK C (readBit read) sign (.inr (j, r₀)) P = true ↔
      ∃ w : Bit,
        w = (read (P.eval (C.innerNodes (0 : Fin 3).succ)) + boolBit (sign j 0)) *
          (read (P.eval (C.innerNodes (1 : Fin 3).succ)) + boolBit (sign j 1)) ∧
        w * (read (P.eval (C.innerNodes (2 : Fin 3).succ)) + boolBit (sign j 2)) = 0 := by
  change (decide (∃ i : Fin 3, readBit read (P.eval (C.innerNodes i.succ)) = sign j i) =
    true) ↔ _
  rw [← clause_equations, decide_eq_true_eq]
  simp only [false_bit_zero]
  unfold readBit
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

end Papers.LowTotalDegree.ProjectionPCPFieldBitClauses

