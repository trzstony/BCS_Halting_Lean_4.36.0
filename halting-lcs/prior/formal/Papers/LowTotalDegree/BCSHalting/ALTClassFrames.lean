module
public import Papers.LowTotalDegree.BCSHalting.ALTFullFrameTransport
import Mathlib.Tactic

/-! In each reconstructed equivalence class, stack the equal-rank
column isometries. The columns realize the exact matrix units of the
class, while distinct classes remain orthogonal in the original space. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassFrames

open Matrix Finset Round ALTAssemblyFrames
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
local notation "M" => Matrix d d ℂ
variable (n r : C → ℕ)

abbrev ModelIndex := Σ c, Fin (n c) × Fin (r c)
abbrev Slot := Σ c, Fin (n c)

def classes (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (c : C) : Matrix d (Fin (n c) × Fin (r c)) ℂ :=
  Matrix.of fun i j => V c j.1 i j.2

def units (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (c : C)
    (i j : Fin (n c)) : M := V c i * (V c j)ᴴ

def frame (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) :
    Matrix d (ModelIndex n r) ℂ := assemble (fun c => Fin (n c) × Fin (r c)) (classes n r V)

def support (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) : M :=
  ∑ c, ∑ j, units n r V c j j

omit [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem class_cogram (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (c : C) :
    classes n r V c * (classes n r V c)ᴴ = ∑ j, units n r V c j j := by
  ext a b
  change (∑ j : Fin (n c) × Fin (r c), V c j.1 a j.2 * star (V c j.1 b j.2)) =
    (∑ j, V c j * (V c j)ᴴ) a b
  rw [Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

omit [Fintype d] [DecidableEq d] [DecidableEq C] in
theorem frame_cogram (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) :
    frame n r V * (frame n r V)ᴴ = support n r V := by
  rw [frame, assemble_cogram, support]
  exact sum_congr rfl fun c _ => class_cogram n r V c

def Gram (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) : Prop :=
  (∀ c j, (V c j)ᴴ * V c j = 1) ∧
  ∀ (u v : Slot n), u ≠ v → (V u.1 u.2)ᴴ * V v.1 v.2 = 0

omit [DecidableEq d] [Fintype C] in
theorem frame_gram (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) : (frame n r V)ᴴ * frame n r V = 1 := by
  ext ⟨c, i, a⟩ ⟨k, j, b⟩
  have hex : ((frame n r V)ᴴ * frame n r V) ⟨c, i, a⟩ ⟨k, j, b⟩ =
      ((V c i)ᴴ * V k j) a b := rfl
  rw [hex, Matrix.one_apply]
  by_cases h : c = k
  · subst k
    by_cases e : i = j
    · subst j
      rw [hg.1, Matrix.one_apply]
      have hh : (⟨c, i, a⟩ : ModelIndex n r) = ⟨c, i, b⟩ ↔ a = b :=
        ⟨fun he => by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
          using he, fun he => by rw [he]⟩
      by_cases h : a = b <;> simp only [hh, h, ite_true, ite_false]
    · have h' : (⟨c, i⟩ : Slot n) ≠ ⟨c, j⟩ := fun he =>
        e (by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using he)
      have h'' : (⟨c, i, a⟩ : ModelIndex n r) ≠ ⟨c, j, b⟩ := fun he =>
        e ((show i = j ∧ a = b by
          simpa only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] using he).1)
      rw [hg.2 _ _ h', Matrix.zero_apply, ite_eq_right h'']
  · have h' : (⟨c, i⟩ : Slot n) ≠ ⟨k, j⟩ := fun he => h (congrArg Sigma.fst he)
    have h'' : (⟨c, i, a⟩ : ModelIndex n r) ≠ ⟨k, j, b⟩ := fun he => h (congrArg Sigma.fst he)
    rw [hg.2 _ _ h', Matrix.zero_apply, ite_eq_right h'']

omit [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem units_star (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (c : C) (i j : Fin (n c)) : (units n r V c i j)ᴴ = units n r V c j i := by
  rw [units, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, units]

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem units_mul (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) (c : C) (i j k l : Fin (n c)) :
    units n r V c i j * units n r V c k l =
      if j = k then units n r V c i l else 0 := by
  unfold units
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V c j)ᴴ (V c k)]
  by_cases h : j = k
  · subst k
    rw [hg.1, Matrix.one_mul, ite_eq_left rfl]
  · have hs : (⟨c, j⟩ : Slot n) ≠ ⟨c, k⟩ := fun he =>
      h (by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using he)
    rw [hg.2 _ _ hs, Matrix.zero_mul, Matrix.mul_zero, ite_eq_right h]

end Papers.LowTotalDegree.BCSHalting.ALTClassFrames
