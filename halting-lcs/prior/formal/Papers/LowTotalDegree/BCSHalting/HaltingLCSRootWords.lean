module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSFiniteMatrixRoots
import Mathlib.Tactic

/-! Literal signed words of the five §4 families. The coefficient
samplers select occurrences of these words, without changing them. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSRootWords

open Matrix HaltingLCSExtendSplits HaltingLCSExtendTable
open HaltingLCSFiniteMatrixRoots HaltingGroupWitness MatrixGroupWords
open FiniteMatrixSpecialization

variable {r : ℕ} {hr : 4 < r} {A B : Type} [Ring A] [Ring B]

abbrev Allowed (r : ℕ) (hr : 4 < r) (i j : Index r) : Prop :=
  (manuscriptGeometry r hr).Allowed i j

inductive Name (r : ℕ) (hr : 4 < r) (A : Type) where
  | root (i j : Index r) (h : Allowed r hr i j) (a : A)
  | binary (g : Table r)

theorem topAllowed {i j : Fin r} (h : i ≠ j) :
    Allowed r hr (.inl i) (.inl j) :=
  ⟨Sum.inl_injective.ne h, le_rfl⟩

def letter (x : Name r hr A) : Word (Name r hr A) := [(x, false)]

def relWord (i j : Index r) (h : Allowed r hr i j) (a : A) : Word (Name r hr A) :=
  letter (.root i j h a)

def tableWord (g h : Table r) : Word (Name r hr A) :=
  [(.binary g, false), (.binary h, false), (.binary (g*h), true)]

def idWord (i j : Fin r) (hij : i ≠ j) : Word (Name r hr A) :=
  [(.binary (Matrix.SpecialLinearGroup.transvection hij 1), false),
    (.root (.inl i) (.inl j) (topAllowed hij) 1, true)]

def compatibleWord (i j k l : Index r) (hij : Allowed r hr i j) (hkl : Allowed r hr k l)
    (a b : A) : Word (Name r hr A) :=
  wordComm (relWord i j hij a) (relWord k l hkl b)

def chainWord (i j k : Index r) (hij : Allowed r hr i j) (hjk : Allowed r hr j k)
    (hik : Allowed r hr i k) (a b : A) : Word (Name r hr A) :=
  wordComm (relWord i j hij a) (relWord j k hjk b) ++ [(.root i k hik (a*b), true)]

def relabelWord (σ : Permutations r) (i j : Index r) (h : Allowed r hr i j)
    (a : A) : Word (Name r hr A) :=
  [(.binary (permTable r σ), false), (.root i j h a, false), (.binary (permTable r σ), true),
    (.root (indexPerm r σ i) (indexPerm r σ j) (indexPerm_allowed hr σ h) a, true)]

variable [Algebra (ZMod 2) B]

def evalName (φ : A →+* B) : Name r hr A → (Matrix (Index r) (Index r) B)ˣ
  | .root i j h a => coeffRoot φ i j h.1 a
  | .binary g => table (J := Fin 6 ⊕ Unit) g

@[simp] theorem eval_rel (φ : A →+* B) (i j : Index r) (h : Allowed r hr i j) (a : A) :
    value (evalName φ) (relWord i j h a) = coeffRoot φ i j h.1 a := by
  simp [relWord, letter, evalName]

theorem kills_rel (φ : A →+* B) (i j : Index r) (h : Allowed r hr i j) (a : A)
    (ha : φ a = 0) : value (evalName φ) (relWord i j h a) = 1 := by
  rw [eval_rel, coeffRoot_relator φ h.1 a ha]

theorem survives_marker (φ : A →+* B) (i j : Index r) (h : Allowed r hr i j) (a : A)
    (ha : φ a ≠ 0) : value (evalName φ) (relWord i j h a) ≠ 1 := by
  rw [eval_rel]
  exact coeffRoot_marker φ h.1 a ha

theorem kills_table (φ : A →+* B) (g h : Table r) :
    value (evalName (hr := hr) φ) (tableWord g h) = 1 := by
  simp [tableWord, HaltingGroupWitness.value, evalName, map_mul]

theorem kills_id (φ : A →+* B) (i j : Fin r) (hij : i ≠ j) :
    value (evalName (hr := hr) φ) (idWord i j hij) = 1 := by
  have h : (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 2) :
      Matrix (Fin r) (Fin r) (ZMod 2)) = 1 + Matrix.single i j 1 := rfl
  simp [idWord, HaltingGroupWitness.value, evalName, table_one_entry _ i j hij h, coeffRoot]

theorem kills_compatible (φ : A →+* B) (i j k l : Index r)
    (hij : Allowed r hr i j) (hkl : Allowed r hr k l)
    (hj : j ≠ k) (hi : i ≠ l) (a b : A) :
    value (evalName φ) (compatibleWord i j k l hij hkl a b) = 1 := by
  rw [compatibleWord, value_wordComm, eval_rel, eval_rel]
  rw [coeffRoot_compatible φ i j k l hij.1 hkl.1 hj hi a b]
  group

theorem kills_chain (φ : A →+* B) (i j k : Index r) (hij : Allowed r hr i j)
    (hjk : Allowed r hr j k) (hik : Allowed r hr i k) (a b : A) :
    value (evalName φ) (chainWord i j k hij hjk hik a b) = 1 := by
  rw [chainWord, value_append, value_wordComm, eval_rel, eval_rel]
  rw [coeffRoot_chain φ i j k hij.1 hjk.1 hik.1 a b]
  simp [HaltingGroupWitness.value, evalName]

theorem kills_relabel (φ : A →+* B) (σ : Permutations r) (i j : Index r)
    (h : Allowed r hr i j) (a : A) :
    value (evalName φ) (relabelWord σ i j h a) = 1 := by
  have hh := table_covariance (J := Fin 6 ⊕ Unit) σ i j h.1 (φ a)
  dsimp only at hh
  simp only [relabelWord, HaltingGroupWitness.value, HaltingConjugacyWords.eval, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, evalName, coeffRoot]
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_one]
  rw [← mul_assoc (table (permTable r σ)), ← mul_assoc, hh]
  exact mul_inv_cancel _

/-- The linear auxiliary labels of one pair have the same additive
interpretation as that pair's public coefficient labels. -/
theorem additive_word_value (φ : A →+* B) (i j : Index r) (h : Allowed r hr i j)
    (xs : List A) :
    value (evalName φ) (xs.map fun a => (.root i j h a, false)) =
      coeffRoot φ i j h.1 xs.sum := by
  induction xs with
  | nil => simp [HaltingGroupWitness.value, coeffRoot, transvectionUnit_zero]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, HaltingGroupWitness.value, HaltingConjugacyWords.eval,
      List.prod_cons, Bool.false_eq_true, ite_false, evalName] at ih ⊢
    rw [ih, coeffRoot_add]

theorem kills_additive_word (φ : A →+* B) (i j : Index r) (h : Allowed r hr i j)
    (xs : List A) (hx : xs.sum = 0) :
    value (evalName φ) (xs.map fun a => (.root i j h a, false)) = 1 := by
  rw [additive_word_value, hx, coeffRoot_relator φ h.1 0 (map_zero φ)]

theorem bounded_families (σ : Permutations r) (g h : Table r) (i j k l : Index r)
    (hij : Allowed r hr i j) (hjk : Allowed r hr j k)
    (hik : Allowed r hr i k) (hkl : Allowed r hr k l) (a b : A) :
    (relWord i j hij a).length = 1 ∧
    (tableWord (A := A) (hr := hr) g h).length = 3 ∧
    (compatibleWord i j k l hij hkl a b).length = 4 ∧
    (chainWord i j k hij hjk hik a b).length = 5 ∧
    (relabelWord σ i j hij a).length = 4 := by
  simp [relWord, letter, tableWord, compatibleWord, wordComm, wordInverse,
    chainWord, relabelWord]

/-- A support envelope for the actual sampled words. It permits every
legal argument, without asserting any of them has positive weight.
Relator coefficients are restricted to the relation span; auxiliary
mask words are allowed only with an actual zero coefficient sum. -/
inductive Tested (R : Set A) : Word (Name r hr A) → Prop where
  | rel (i j : Index r) (h : Allowed r hr i j) (a : A) (ha : a ∈ R) :
      Tested R (relWord i j h a)
  | mul (g h : Table r) : Tested R (tableWord g h)
  | identify (i j : Fin r) (h : i ≠ j) : Tested R (idWord i j h)
  | commute (i j k l : Index r) (hij : Allowed r hr i j) (hkl : Allowed r hr k l)
      (hj : j ≠ k) (hi : i ≠ l) (a b : A) :
      Tested R (compatibleWord i j k l hij hkl a b)
  | chain (i j k : Index r) (hij : Allowed r hr i j) (hjk : Allowed r hr j k)
      (hik : Allowed r hr i k) (a b : A) :
      Tested R (chainWord i j k hij hjk hik a b)
  | relabel (σ : Permutations r) (i j : Index r) (h : Allowed r hr i j) (a : A) :
      Tested R (relabelWord σ i j h a)
  | additive (i j : Index r) (h : Allowed r hr i j) (xs : List A) (hx : xs.sum = 0)
      (hL : xs.length ≤ 4) : Tested R (xs.map fun a => (.root i j h a, false))

theorem tested_length {R : Set A} {w : Word (Name r hr A)} (h : Tested R w) :
    w.length ≤ 5 := by
  cases h <;> simp [relWord, letter, tableWord, idWord, compatibleWord, wordComm, wordInverse,
    chainWord, relabelWord]; omega

theorem tested_value (φ : A →+* B) {R : Set A} (hR : ∀ a ∈ R, φ a = 0)
    {w : Word (Name r hr A)} (h : Tested R w) : value (evalName φ) w = 1 := by
  cases h with
  | rel i j h a ha => exact kills_rel φ i j h a (hR a ha)
  | mul g h => exact kills_table φ g h
  | identify i j h => exact kills_id φ i j h
  | commute i j k l hij hkl hj hi a b => exact kills_compatible φ i j k l hij hkl hj hi a b
  | chain i j k hij hjk hik a b => exact kills_chain φ i j k hij hjk hik a b
  | relabel σ i j h a => exact kills_relabel φ σ i j h a
  | additive i j h xs hx _ => exact kills_additive_word φ i j h xs hx

theorem span_killed [Algebra (ZMod 2) A] (φ : A →ₐ[ZMod 2] B) (r0 : Set A)
    (h : ∀ a ∈ r0, φ a = 0) :
    ∀ a ∈ Submodule.span (ZMod 2) r0, φ a = 0 := by
  intro a ha
  have hs : Submodule.span (ZMod 2) r0 ≤ LinearMap.ker φ.toLinearMap :=
    Submodule.span_le.mpr h
  exact hs ha

/-- All tested words have one and the same finite group witness.
The marker is an actually nontrivial off-diagonal matrix unit. -/
theorem finite_root_model [Finite B] (φ : A →+* B)
    (R : Set A) (hR : ∀ a ∈ R, φ a = 0) (i j : Index r) (h : Allowed r hr i j)
    (w : A) (hw : φ w ≠ 0) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : Name r hr A → G),
      (∀ u, Tested R u → value f u = 1) ∧ value f (relWord i j h w) ≠ 1 := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Finite (Matrix (Index r) (Index r) B) := inferInstance
  let hfin : Finite (Matrix (Index r) (Index r) B)ˣ :=
    Finite.of_injective Units.val Units.val_injective
  exact ⟨_, inferInstance, hfin, evalName φ, fun _ hu => tested_value φ hR hu,
    survives_marker φ i j h w hw⟩

end Papers.LowTotalDegree.BCSHalting.HaltingLCSRootWords
