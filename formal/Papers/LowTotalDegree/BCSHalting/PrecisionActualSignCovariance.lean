module

public import Papers.LowTotalDegree.BCSHalting.PrecisionAmbientSignCovariance
public import Papers.LowTotalDegree.BCSHalting.PrecisionComponentSigns
import Mathlib.Tactic

/-! Actual compiler tokens for the finite sign identities. The ambient
unitary representation supplies every identity before it is localized. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionActualSignCovariance

open Turing Filter Matrix MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionTableAction
open PrecisionSelectedKills PrecisionCountersequenceAction PrecisionAmbientCenter
open PrecisionAmbientSignCovariance
open PrecisionComponentSigns PrecisionTransvectionLists PrecisionGateLists
open TracialUnitaryQuotient MatrixRationalSOSSearch MatrixSOSKazhdanInputs
open HaltingGroupWitness (value value_cons value_nil)
open FourRelatorCompiler (witness)
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)

abbrev RootIndex (n : ℕ) := OffDiagonal (n + 1 + 3)

def token (ij : RootIndex n) (p : P) (hp : ∀ i, p ∈ B (f a i) (w i) (k a i))
    (i : ℕ) : Token n (f a) w (k a) i :=
  ⟨canonicalP (n + 1) (elementaryWord (n + 1) ij p), by
    apply selected_products
    apply (products_spec _ _ _ _).mpr
    refine ⟨[elementaryWord (n + 1) ij p], (a i).hk, ?_, by simp⟩
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact (elementaryWords_spec _ _ _).mpr ⟨ij, p, hp i, rfl⟩⟩

theorem witness_available (i : ℕ) : evaluate witness ∈ B (f a i) (w i) (k a i) := by
  apply depthClosure_base
  exact (mem_gateValues _ _ _).2 (Or.inr
    ⟨witness, List.mem_cons_self .., witness, mem_syntaxGates witness, rfl⟩)

theorem token_image (hk : Tendsto (k a) l atTop) (ij : RootIndex n) (p : P)
    (hp : ∀ i, p ∈ B (f a i) (w i) (k a i)) :
    q l (N a) (fun i => PrecisionTripleBudget.measured n (a i).unitary (token a ij p hp i).val) =
      representation l a hk (pIncl (n + 1)
        (topRoot (n + 1) ij.val.1 ij.val.2 ij.property
          (algebraEquiv.symm (ExecutableFreePolynomial.value p)))) := by
  let W := relabel (pLabel (n + 1)) (canonicalP (n + 1) (elementaryWord (n + 1) ij p))
  change wordImage l a W = _
  rw [← representation_word l a hk]
  congr 1
  apply Subtype.ext
  change value (letterValue (n + 1) (FreeAlgebra.ι (ZMod 2))) W = _
  unfold W
  rw [value_relabel]
  have hw := congrArg Subtype.val (canonicalP_spec (n + 1) (elementaryWord (n + 1) ij p))
  change value (pValue (n + 1)) (canonicalP (n + 1) (elementaryWord (n + 1) ij p)) =
    value (pValue (n + 1)) (elementaryWord (n + 1) ij p) at hw
  change value (pValue (n + 1)) (canonicalP (n + 1) (elementaryWord (n + 1) ij p)) = _
  rw [hw, elementaryWord_value]
  rfl

def letterToken (s : PLetter (n + 1)) (i : ℕ) : Token n (f a) w (k a) i :=
  ⟨canonicalP (n + 1) [(s, false)], List.mem_map.mpr ⟨_,
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨s, by simp, rfl⟩)), rfl⟩⟩

theorem letter_image (hk : Tendsto (k a) l atTop) (s : PLetter (n + 1)) :
    q l (N a) (fun i => PrecisionTripleBudget.measured n (a i).unitary (letterToken a s i).val) =
      representation l a hk (pIncl (n + 1)
        (topRoot (n + 1) s.1.val.1 s.1.val.2 s.1.property
          (coeff (FreeAlgebra.ι (ZMod 2)) s.2))) := by
  let W := relabel (pLabel (n + 1)) (canonicalP (n + 1) [(s, false)])
  change wordImage l a W = _
  rw [← representation_word l a hk]
  congr 1
  apply Subtype.ext
  change value (letterValue (n + 1) (FreeAlgebra.ι (ZMod 2))) W = _
  unfold W
  rw [value_relabel]
  have hw := congrArg Subtype.val (canonicalP_spec (n + 1) [(s, false)])
  change value (pValue (n + 1)) (canonicalP (n + 1) [(s, false)]) =
    value (pValue (n + 1)) [(s, false)] at hw
  change value (pValue (n + 1)) (canonicalP (n + 1) [(s, false)]) = _
  rw [hw]
  simp only [value_cons, value_nil, Bool.false_eq_true, ite_false, mul_one]
  rfl

abbrev HSign (n : ℕ) := Fin (n + 1 + 3)

def represented (hk : Tendsto (k a) l atTop) (Z : HSign n → Seqs (N a)) : Prop :=
  ∀ j, q l (N a) (Z j) = representation l a hk (hIncl (n + 1) (hCentral (n + 1) j 1))

theorem binary_covariance (hk : Tendsto (k a) l atTop) (Z : HSign n → Seqs (N a))
    (hZ : represented a l hk Z) (ij : RootIndex n) (j : HSign n) :
    let t := q l (N a)
      (fun i => PrecisionTripleBudget.measured n (a i).unitary (letterToken a (ij, 0) i).val)
    t * q l (N a) (Z j) =
      q l (N a) (if ij.val.2 = j then Z j * Z ij.val.1 else Z j) * t := by
  have he := topRoot_covariance (n + 1) (representation l a hk)
    ij.val.1 ij.val.2 j ij.property 1 1
  dsimp only at he ⊢
  rw [letter_image a l hk, coeff_one, hZ j]
  split
  · rename_i e
    rw [map_mul, hZ j, hZ ij.val.1]
    rw [ite_eq_left e, mul_one] at he
    exact mul_inv_eq_iff_eq_mul.mp he
  · rename_i e
    rw [hZ j]
    rw [ite_eq_right e] at he
    exact mul_inv_eq_iff_eq_mul.mp he

theorem column_invariant (hk : Tendsto (k a) l atTop) (Z : HSign n → Seqs (N a))
    (hZ : represented a l hk Z) (s : POneLetter (n + 1)) :
    let t := q l (N a)
      (fun i => PrecisionTripleBudget.measured n (a i).unitary (letterToken a s.val i).val)
    t * q l (N a) (Z 0) = q l (N a) (Z 0) * t := by
  dsimp only
  rw [letter_image a l hk, hZ 0]
  exact (topRoot_column_invariant (n + 1) (representation l a hk) s.val.1.val.1
    s.val.1.val.2 s.val.1.property s.property (coeff (FreeAlgebra.ι (ZMod 2)) s.val.2) 1).eq

def markIndex (n : ℕ) : RootIndex n :=
  ⟨(topThree (n + 1) 0, topThree (n + 1) 1), (topThree (n + 1)).injective.ne (by decide)⟩

def markToken (i : ℕ) : Token n (f a) w (k a) i :=
  token a (markIndex n) (evaluate witness) (witness_available a) i

theorem marked_covariance (hk : Tendsto (k a) l atTop) (Z₂ Z : Seqs (N a))
    (hZ₂ : q l (N a) Z₂ =
      representation l a hk (hIncl (n + 1) (hCentral (n + 1) (topThree (n + 1) 1) 1)))
    (hMark : q l (N a) Z = q l (N a) (fun i => value (a i).unitary (markedWord (n + 1)))) :
    let t := q l (N a)
      (fun i => PrecisionTripleBudget.measured n (a i).unitary (markToken a i).val)
    t * q l (N a) Z₂ = q l (N a) (Z₂ * Z) * t := by
  have hc := detecting_covariance (n + 1) (representation l a hk)
  dsimp only at hc ⊢
  rw [map_mul, hZ₂, hMark]
  have hmark := representation_word l a hk (markedWord (n + 1))
  change _ = q l (N a) (fun i => value (a i).unitary (markedWord (n + 1))) at hmark
  rw [← hmark]
  simp only [markToken]
  rw [token_image a l hk]
  have hvalue : algebraEquiv.symm (ExecutableFreePolynomial.value (evaluate witness)) =
      witness.polynomial := by
    rw [evaluate_exact, ← polynomial_to_model, AlgEquiv.symm_apply_apply]
  rw [hvalue]
  exact mul_inv_eq_iff_eq_mul.mp hc

end Papers.LowTotalDegree.BCSHalting.PrecisionActualSignCovariance
