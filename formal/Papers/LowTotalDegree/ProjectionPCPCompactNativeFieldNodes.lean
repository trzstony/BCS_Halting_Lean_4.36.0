module

public import Papers.LowTotalDegree.ProjectionPCPCompactNativeModel
import Mathlib.Tactic

/-! The forced-node arrays are exactly the first three and four native
field words. Their complementary supports are the respective list drops. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeFieldNodes

open Finset Cslib.Logic.PL
open ProjectionPCPCompactGame ProjectionPCPCompactNativeModel
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeFieldOrder ProjectionPCPFieldBitChosenField
open ProjectionPCPFieldBitNativeModulus ProjectionPCPCurves ProjectionPCPChosenParameters

variable {F : Type} [Fintype F] [DecidableEq F] {q p : ℕ}

theorem mem_outside_label_prefix (e : F ≃ Fin q) (hp : p ≤ q) (x : F) :
    x ∈ outside (fun j => e.symm (Fin.castLE hp j)) ↔ p ≤ (e x).val := by
  rw [mem_outside]
  constructor
  · intro h
    by_contra! ht
    apply h ⟨(e x).val, ht⟩
    apply e.injective
    rw [Equiv.apply_symm_apply]
    rfl
  · intro h j hx
    have hv := congrArg (fun a => (e a).val) hx
    simp only [Equiv.apply_symm_apply, Fin.val_castLE] at hv
    omega

theorem chosenFieldWords_take_exact {n p : ℕ} (hn : 2 < n) (hp : p ≤ fieldSize n)
    (m : Vector (ZMod 2) (fieldBits n + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = fieldBits n) :
    (chosenFieldWords n).take p =
      List.ofFn (fun i : Fin p => encodedFieldWord m hm hd ((fieldLabel m hm hd).symm
        (Fin.castLE hp i))) := by
  rw [chosenFieldWords_order hn m hm hd]
  apply List.ext_getElem (by
    simp only [List.length_take, List.length_ofFn]
    change min p (fieldSize n) = p
    exact min_eq_left hp)
  intro j hj hj'
  simp only [List.getElem_take, List.getElem_ofFn]
  rfl

variable (φ : CNF ℕ) (hφ : 0 < φ.length)
variable (v : Vector (ZMod 2) (fieldBits (size φ) + 1))
variable (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))

set_option maxHeartbeats 800000 in
-- Resolve the chosen radix dimensions before applying the prefix lemma.
include hφ in
theorem nativeNodes3_exact :
    (chosenFieldWords (size φ)).take 3 =
      List.ofFn (fun i : Fin 3 => word φ v hm hd (nodes3 φ v hm hd i)) := by
  have h4 : 4 ≤ fieldSize (size φ) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (bits_two (size φ))
  have hp : 3 ≤ fieldSize (size φ) := (by decide : 3 ≤ 4).trans h4
  have H := chosenFieldWords_take_exact (size_gt_two φ hφ) hp v hm hd
  rw [H]
  simp only [word, nodes3, Function.Embedding.coe_trans, Function.comp_def,
    Fin.coe_castLEEmb, Equiv.toEmbedding_apply, ProjectionPCPCompactNativeModel.labels]
  congr 1

set_option maxHeartbeats 800000 in
-- Resolve the chosen radix dimensions before applying the prefix lemma.
include hφ in
theorem nativeNodes4_exact :
    (chosenFieldWords (size φ)).take 4 =
      List.ofFn (fun i : Fin 4 => word φ v hm hd (nodes4 φ v hm hd i)) := by
  have hp : 4 ≤ fieldSize (size φ) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (bits_two (size φ))
  have H := chosenFieldWords_take_exact (size_gt_two φ hφ) hp v hm hd
  rw [H]
  simp only [word, nodes4, Function.Embedding.coe_trans, Function.comp_def,
    Fin.coe_castLEEmb, Equiv.toEmbedding_apply, ProjectionPCPCompactNativeModel.labels]
  congr 1

end Papers.LowTotalDegree.ProjectionPCPCompactNativeFieldNodes
