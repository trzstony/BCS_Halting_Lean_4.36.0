module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineWitness
public import Papers.LowTotalDegree.BCSHalting.ExecutableFreePolynomial
import Mathlib.Tactic

/-! The exact fixed matrix group's word problem is decidable by concrete
finite polynomial normalization. This format represents each entry as a
list of monomials over the three generators, keeping the actual generator
and inverse-letter conventions of the machine compiler. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ExecutableMatrixWord

open MatrixMachineWitness FourRelatorCompiler FiniteMatrixSpecialization
open HaltingGroupWitness (Word value value_cons value_nil)
open ExecutableFreePolynomial (Poly RingModel product same same_iff word)
open scoped BigOperators

abbrev P := Poly Generator
abbrev R := RingModel Generator
abbrev Mat (m : ℕ) := Fin m → Fin m → P

def identityCode (m : ℕ) : Mat m := fun i j => if i = j then [[]] else []

def multiplyCode {m : ℕ} (a b : Mat m) : Mat m := fun i j =>
  (List.finRange m).flatMap fun l => product (a i l) (b l j)

noncomputable def matrixValue {m : ℕ} (a : Mat m) : Matrix (Fin m) (Fin m) R :=
  fun i j => ExecutableFreePolynomial.value (a i j)

@[simp] theorem matrixValue_identity (m : ℕ) : matrixValue (identityCode m) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matrixValue, identityCode, Matrix.one_apply, h]

private theorem value_flatMap {I : Type} (l : List I) (f : I → P) :
    ExecutableFreePolynomial.value (l.flatMap f) =
      (l.map (fun j => ExecutableFreePolynomial.value (f j))).sum := by
  induction l <;> simp_all

private theorem sum_finRange {m : ℕ} (f : Fin m → R) :
    ((List.finRange m).map f).sum = ∑ i, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih, Fin.sum_univ_succ]
    rfl

@[simp] theorem matrixValue_multiply {m : ℕ} (a b : Mat m) :
    matrixValue (multiplyCode a b) = matrixValue a * matrixValue b := by
  ext i j
  simp [matrixValue, multiplyCode, Matrix.mul_apply, value_flatMap, sum_finRange]

def coeffCode (s : Coefficient) : P := ![[[]], [[.x]], [[.y]], [[.z]]] s

theorem value_coeffCode (s : Coefficient) :
    ExecutableFreePolynomial.value (coeffCode s) = coeff (fun g => word [g]) s := by
  fin_cases s <;> simp [coeffCode, coeff]

def transvectionCode {m : ℕ} (i j : Fin m) (s : P) : Mat m :=
  fun x y => identityCode m x y ++ (if i = x ∧ j = y then s else [])

theorem matrixValue_transvection {m : ℕ} (i j : Fin m) (h : i ≠ j) (s : P) :
    matrixValue (transvectionCode i j s) =
      (transvectionUnit i j h (ExecutableFreePolynomial.value s)).val := by
  apply Matrix.ext
  intro x y
  change ExecutableFreePolynomial.value (identityCode m x y ++
    (if i = x ∧ j = y then s else [])) =
      (1 + Matrix.single i j (ExecutableFreePolynomial.value s)) x y
  have hid : ExecutableFreePolynomial.value (identityCode m x y) = (1 : Matrix _ _ R) x y :=
    congrArg (fun a : Matrix (Fin m) (Fin m) R => a x y) (matrixValue_identity m)
  rw [ExecutableFreePolynomial.value_append, Matrix.add_apply, hid]
  congr 1
  by_cases hc : i = x ∧ j = y <;> simp [Matrix.single, hc]

def letterCode (n : ℕ) : MatrixMachineWitness.Letter n → Mat (n + 8)
  | .inl (p, s) => transvectionCode (top n p.val.1) (top n p.val.2) (coeffCode s)
  | .inr (.inl (p, s)) => transvectionCode (middle n p.val.1) (middle n p.val.2) (coeffCode s)
  | .inr (.inr (.inl (i, j))) => transvectionCode (top n i) (middle n j) [[]]
  | .inr (.inr (.inr j)) => transvectionCode (middle n j) (last n) [[]]

theorem matrixValue_letter (n : ℕ) (s : MatrixMachineWitness.Letter n) :
    matrixValue (letterCode n s) = (letterValue n (fun g => word [g]) s).val := by
  rcases s with ⟨p, t⟩ | ⟨p, t⟩ | ⟨i, j⟩ | j
  · rw [letterCode, matrixValue_transvection _ _ ((top n).injective.ne p.property),
      value_coeffCode]
    rfl
  · rw [letterCode, matrixValue_transvection _ _ ((middle n).injective.ne p.property),
      value_coeffCode]
    rfl
  · rw [letterCode, matrixValue_transvection _ _ (top_ne_middle n i j)]
    simp [letterValue]
  · rw [letterCode, matrixValue_transvection _ _ (middle_ne_last n j)]
    simp [letterValue]

private theorem add_self_zero (a : R) : a + a = 0 := by
  have h : (2 : R) = 0 := by
    change (2 : ℕ) = (0 : R)
    rw [← map_natCast (algebraMap (ZMod 2) R), ZMod.natCast_self, map_zero]
  rw [← two_mul, h, zero_mul]

theorem letter_sq (n : ℕ) (s : MatrixMachineWitness.Letter n) :
    let g := letterValue n (fun g => word [g]) s
    g * g = 1 := by
  rcases s with ⟨p, t⟩ | ⟨p, t⟩ | ⟨i, j⟩ | j
  · exact transvectionUnit_involutory ((top n).injective.ne p.property) (add_self_zero _)
  · exact transvectionUnit_involutory ((middle n).injective.ne p.property) (add_self_zero _)
  · exact transvectionUnit_involutory (top_ne_middle n i j) (add_self_zero _)
  · exact transvectionUnit_involutory (middle_ne_last n j) (add_self_zero _)

def wordCode (n : ℕ) : Word (MatrixMachineWitness.Letter n) → Mat (n + 8)
  | [] => identityCode (n + 8)
  | (s, _) :: u => multiplyCode (letterCode n s) (wordCode n u)

theorem matrixValue_word (n : ℕ) (u : Word (MatrixMachineWitness.Letter n)) :
    matrixValue (wordCode n u) = (value (letterValue n (fun g => word [g])) u).val := by
  induction u with
  | nil => simp [wordCode]
  | cons s u ih =>
    obtain ⟨s, b⟩ := s
    have hs : (letterValue n (fun g => word [g]) s)⁻¹ = letterValue n (fun g => word [g]) s :=
      inv_eq_of_mul_eq_one_right (letter_sq n s)
    cases b <;> simp [wordCode, matrixValue_letter, ih, hs]

/-- Executable decision procedure on the unmodified inverse-bit word. -/
def trueWord (n : ℕ) (u : Word (MatrixMachineWitness.Letter n)) : Bool :=
  let M := wordCode n u
  decide (∀ i j, same (M i j) (identityCode (n + 8) i j) = true)

theorem trueWord_iff_model (n : ℕ) (u : Word (MatrixMachineWitness.Letter n)) :
    trueWord n u = true ↔ value (letterValue n (fun g => word [g])) u = 1 := by
  rw [trueWord, decide_eq_true_eq]
  simp only [same_iff]
  have hMatrix :
      (∀ i j, ExecutableFreePolynomial.value (wordCode n u i j) =
        ExecutableFreePolynomial.value (identityCode (n + 8) i j)) ↔
      matrixValue (wordCode n u) = matrixValue (identityCode (n + 8)) := by
    exact ⟨fun h => Matrix.ext h, fun h i j => congrArg (fun M => M i j) h⟩
  rw [hMatrix, matrixValue_identity, matrixValue_word]
  exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

theorem trueWord_iff (n : ℕ) (u : Word (MatrixMachineWitness.Letter n)) :
    trueWord n u = true ↔ value (letterValue n (FreeAlgebra.ι (ZMod 2))) u = 1 := by
  rw [trueWord_iff_model]
  let φ : FreeAlgebra (ZMod 2) Generator ≃ₐ[ZMod 2] R :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid
  have hi : (fun g => φ (FreeAlgebra.ι (ZMod 2) g)) = fun g => word [g] := by
    funext g
    simp [φ, FreeAlgebra.equivMonoidAlgebraFreeMonoid, word, MonoidAlgebra.of]
  have hw := specialize_value n φ.toRingEquiv.toRingHom (FreeAlgebra.ι (ZMod 2)) u
  change _ = value (letterValue n (fun g => φ (FreeAlgebra.ι (ZMod 2) g))) u at hw
  rw [hi] at hw
  rw [← hw]
  refine ⟨?_, fun h => by rw [h, map_one]⟩
  intro h
  apply Units.ext
  ext i j
  apply φ.injective
  have hh := congrArg (fun g : (Matrix (Index n) (Index n) R)ˣ => g.val i j) h
  have h1 := congrArg (fun g : (Matrix (Index n) (Index n) R)ˣ => g.val i j)
    (map_one (specialize (ι := Index n) φ.toRingEquiv.toRingHom))
  exact hh.trans h1.symm

end Papers.LowTotalDegree.BCSHalting.ExecutableMatrixWord
