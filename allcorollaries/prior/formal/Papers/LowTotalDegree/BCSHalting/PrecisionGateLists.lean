module

public import Papers.LowTotalDegree.BCSHalting.ExecutableMatrixWord
public import Papers.LowTotalDegree.BCSHalting.MatrixGroupGeneration
public import Mathlib.Data.List.Dedup
import Mathlib.Tactic

/-! Executable normalized gate values and bounded-depth closures from the
four circuits and the distinguished polynomial of §6. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionGateLists

open ExecutableFreePolynomial MatrixMachineWitness
open FourRelatorCompiler (Generator)
open RelatorExpr

abbrev P := ExecutableFreePolynomial.Poly Generator
abbrev R := ExecutableFreePolynomial.RingModel Generator

private theorem support_mem_input {p : P} {w : List Generator} (h : w ∈ support p) :
    w ∈ p := by
  induction p with
  | nil => simp [support] at h
  | cons v p ih =>
    by_cases he : w = v
    · simp [he]
    · by_cases hv : v ∈ support p
      · have hm := (Finset.mem_erase.mp (by simpa [support, hv] using h)).2
        exact List.mem_cons_of_mem _ (ih hm)
      · exact List.mem_cons_of_mem _ (ih (by simpa [support, hv, he] using h))

/-- Keep exactly the monomials of odd multiplicity, once each. -/
def normalize (p : P) : P :=
  p.dedup.filter fun w => decide (w ∈ support p)

theorem normalize_mem (p : P) (w : List Generator) :
    w ∈ normalize p ↔ w ∈ support p := by
  simp only [normalize, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨support_mem_input h, h⟩⟩

theorem normalize_nodup (p : P) : (normalize p).Nodup :=
  (List.nodup_dedup p).filter _

private theorem support_nodup {p : P} (h : p.Nodup) {w : List Generator} :
    w ∈ support p ↔ w ∈ p := by
  induction p with
  | nil => simp [support]
  | cons v p ih =>
    obtain ⟨hv, hp⟩ := List.nodup_cons.mp h
    have hv' : v ∉ support p := fun hmem => hv (support_mem_input hmem)
    simp [support, hv', ih hp]

theorem normalize_preserves (p : P) : value (normalize p) = value p := by
  apply (same_iff (normalize p) p).mp
  rw [same, decide_eq_true_eq, Finset.ext_iff]
  intro w
  exact (support_nodup (normalize_nodup p)).trans (normalize_mem p w)

def plus (p q : P) : P := normalize (p ++ q)
def times (p q : P) : P := normalize (product p q)

@[simp] theorem value_plus (p q : P) : value (plus p q) = value p + value q := by
  rw [plus, normalize_preserves, value_append]
@[simp] theorem value_times (p q : P) : value (times p q) = value p * value q := by
  rw [times, normalize_preserves, value_product]

def evaluate : RelatorExpr Generator → P
  | .one => [[]]
  | .var g => [[g]]
  | .add l r => plus (evaluate l) (evaluate r)
  | .sub l r => plus (evaluate l) (evaluate r)
  | .mul l r => times (evaluate l) (evaluate r)

private theorem neg_eq (x : R) : -x = x := by
  have h : (2 : R) = 0 := by
    change (2 : ℕ) = (0 : R)
    rw [← map_natCast (algebraMap (ZMod 2) R), ZMod.natCast_self, map_zero]
  have hz : x + x = 0 := by rw [← two_mul, h, zero_mul]
  exact (eq_neg_of_add_eq_zero_left hz).symm

theorem evaluate_exact (p : RelatorExpr Generator) :
    value (evaluate p) = eval (fun g => word [g]) p := by
  induction p <;> simp_all [evaluate, eval, sub_eq_add_neg, neg_eq]

def syntaxGates : RelatorExpr Generator → List (RelatorExpr Generator)
  | .one => [.one]
  | .var g => [.var g]
  | .add l r => .add l r :: (syntaxGates l ++ syntaxGates r)
  | .sub l r => .sub l r :: (syntaxGates l ++ syntaxGates r)
  | .mul l r => .mul l r :: (syntaxGates l ++ syntaxGates r)

theorem mem_syntaxGates (p : RelatorExpr Generator) : p ∈ syntaxGates p := by
  cases p <;> simp [syntaxGates]

def constants : List P := [[], [[]], [[.x]], [[.y]], [[.z]]]

def gateValues (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator) : List P :=
  constants ++ ((w :: List.ofFn f).flatMap syntaxGates).map evaluate

theorem mem_gateValues (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator) (p : P) :
    p ∈ gateValues f w ↔ p ∈ constants ∨
      ∃ r ∈ w :: List.ofFn f, ∃ q ∈ syntaxGates r, evaluate q = p := by
  simp only [gateValues, List.mem_append, List.mem_map, List.mem_flatMap]
  tauto

def oneLevel (l : List P) : List P :=
  l ++ l.flatMap fun a => l.flatMap fun b => [plus a b, times a b]

def depthClosure (D : List P) : ℕ → List P
  | 0 => D
  | n + 1 => oneLevel (depthClosure D n)

def values (D : List P) : Set R := {r | ∃ p ∈ D, value p = r}

/-- Semantic depth starts with the original gate values and each next
level adds all sums and products without dropping prior values. -/
def semDepth (D : Set R) : ℕ → Set R
  | 0 => D
  | n + 1 =>
    let E := semDepth D n
    E ∪ {r | ∃ a ∈ E, ∃ b ∈ E, r = a + b ∨ r = a * b}

theorem oneLevel_values (l : List P) :
    values (oneLevel l) =
      values l ∪ {r | ∃ a ∈ values l, ∃ b ∈ values l, r = a + b ∨ r = a * b} := by
  ext r
  simp only [values, oneLevel, Set.mem_ofPred_eq, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
  constructor
  · rintro ⟨p, hp | ⟨a, ha, b, hb, rfl | rfl⟩, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨value a, ⟨a, ha, rfl⟩, value b, ⟨b, hb, rfl⟩, Or.inl (value_plus a b)⟩
    · exact Or.inr ⟨value a, ⟨a, ha, rfl⟩, value b, ⟨b, hb, rfl⟩, Or.inr (value_times a b)⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl | rfl⟩)
    · exact ⟨p, Or.inl hp, rfl⟩
    · exact ⟨plus a b, Or.inr ⟨a, ha, b, hb, Or.inl rfl⟩, value_plus a b⟩
    · exact ⟨times a b, Or.inr ⟨a, ha, b, hb, Or.inr rfl⟩, value_times a b⟩

theorem depthClosure_values (D : List P) (k : ℕ) :
    values (depthClosure D k) = semDepth (values D) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [depthClosure, oneLevel_values, ih, semDepth]

def B (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator) (k : ℕ) : List P :=
  depthClosure (gateValues f w) k

theorem depthClosure_mono (D : List P) (k : ℕ) : depthClosure D k ⊆ depthClosure D (k + 1) :=
  fun _ h => List.mem_append_left _ h

theorem depthClosure_base (D : List P) (k : ℕ) : D ⊆ depthClosure D k := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact fun _ h => depthClosure_mono D k (ih h)

theorem equation_mem_B (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)
    (k : ℕ) (i : Fin 4) : evaluate (f i) ∈ B f w k := by
  apply depthClosure_base
  apply (mem_gateValues f w _).mpr
  exact Or.inr ⟨f i, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩),
    f i, mem_syntaxGates (f i), rfl⟩

/-- Rebuild a ring expression for a normalized finite polynomial. -/
def monomialExpr : List Generator → RelatorExpr Generator
  | [] => 1
  | g :: l => .mul (.var g) (monomialExpr l)

def polynomialExpr (p : P) : RelatorExpr Generator := sum (p.map monomialExpr)

theorem eval_monomialExpr (l : List Generator) :
    eval (fun g => word [g]) (monomialExpr l) = word l := by
  induction l with
  | nil => simp [monomialExpr]
  | cons g l ih =>
    rw [monomialExpr, eval, ih]
    change word [g] * word l = word (g :: l)
    exact (word_append [g] l).symm

theorem eval_polynomialExpr (p : P) :
    eval (fun g => word [g]) (polynomialExpr p) = value p := by
  rw [polynomialExpr, eval_sum, List.map_map]
  simp [Function.comp_def, eval_monomialExpr, value]

noncomputable def algebraEquiv : MatrixMachineWitness.A ≃ₐ[ZMod 2] R :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

theorem polynomial_to_model (p : RelatorExpr Generator) :
    algebraEquiv p.polynomial = eval (fun g => word [g]) p := by
  have hi (g : Generator) : algebraEquiv (FreeAlgebra.ι (ZMod 2) g) = word [g] := by
    simp [algebraEquiv, FreeAlgebra.equivMonoidAlgebraFreeMonoid, word, MonoidAlgebra.of]
  induction p <;> simp_all [polynomial, eval]

theorem polynomialExpr_exact (p : P) :
    (polynomialExpr p).polynomial = algebraEquiv.symm (value p) := by
  apply algebraEquiv.injective
  rw [algebraEquiv.apply_symm_apply, polynomial_to_model, eval_polynomialExpr]

end Papers.LowTotalDegree.BCSHalting.PrecisionGateLists
