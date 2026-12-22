module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitSoundness
import Mathlib.Tactic

/-! Ordered and potentially repeated view slots and exact weighted Hamming
distance. The classical robust proximity condition and the native emitter
are separate inputs; no sampler execution is asserted here. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeView

open Finset CVY CVY.Weighted
open scoped BigOperators

abbrev Word (k : ℕ) := Fin k → Bit

/-- The data of a family of legal linear views, with repeated slots legal. -/
structure Views (k : ℕ) (R : Type) where
  width : R → ℕ
  positive : ∀ r, 0 < width r
  index : (r : R) → Fin (width r) → Fin k
  legal : (r : R) → Submodule Bit (Word (width r))

variable {k n : ℕ} {R : Type} [Fintype R]

def restrict (V : Views k R) (r : R) (w : Word k) : Word (V.width r) :=
  fun s => w (V.index r s)

def slotLaw (V : Views k R) (p : PMF R) : PMF (Fin k) :=
  p.bind fun r =>
    letI : Nonempty (Fin (V.width r)) := ⟨⟨0, V.positive r⟩⟩
    (bitUniform (Fin (V.width r))).map (V.index r)

theorem expect_slotLaw (V : Views k R) (p : PMF R) (f : Fin k → ℝ) :
    bitRealExpect (slotLaw V p) f =
      bitRealExpect p (fun r => 𝔼 s : Fin (V.width r), f (V.index r s)) := by
  simp only [slotLaw, bitRealExpect_bind, bitRealExpect_map, bitRealExpect_uniform,
    Function.comp_apply]

/-- The CVY bit law is the equal mixture of the input law, pushed to the
original bit names, and the exact ordered-slot marginal. -/
def mixedLaw (V : Views k R) (p : PMF R) (input : Fin n → Fin k)
    (μ : PMF (Fin n)) : PMF (Fin k) :=
  (bitUniform Bool).bind (fun b => if b then μ.map input else slotLaw V p)

omit [Fintype R] in
theorem expect_mixedLaw (V : Views k R) (p : PMF R) (input : Fin n → Fin k)
    (μ : PMF (Fin n)) (f : Fin k → ℝ) :
    bitRealExpect (mixedLaw V p input μ) f =
      (bitRealExpect μ (f ∘ input) + bitRealExpect (slotLaw V p) f) / 2 := by
  rw [mixedLaw, bitRealExpect_fair]
  simp only [ite_true, Bool.false_eq_true, ite_false, bitRealExpect_map]

omit [Fintype R] in
theorem mixedLaw_controls (V : Views k R) (p : PMF R) (input : Fin n → Fin k)
    (μ : PMF (Fin n)) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    bitRealExpect μ (f ∘ input) ≤ 2 * bitRealExpect (mixedLaw V p input μ) f ∧
    bitRealExpect (slotLaw V p) f ≤ 2 * bitRealExpect (mixedLaw V p input μ) f := by
  rw [expect_mixedLaw]
  have h1 : 0 ≤ bitRealExpect μ (f ∘ input) := realExpect_nonneg μ (fun j => hf (input j))
  have h2 : 0 ≤ bitRealExpect (slotLaw V p) f := realExpect_nonneg (slotLaw V p) hf
  constructor <;> linarith

def mismatch (a b : Bit) : ℝ := if a ≠ b then 1 else 0

def distPMF {T : Type} [Fintype T] (p : PMF T) (a b : T → Bit) : ℝ :=
  bitRealExpect p (fun j => mismatch (a j) (b j))

def distView (V : Views k R) (r : R) (a b : Word (V.width r)) : ℝ :=
  𝔼 s : Fin (V.width r), mismatch (a s) (b s)

theorem bestExists {T : Type} [Finite T] [Nonempty T] (f : T → ℝ) :
    ∃ a : T, ∀ b : T, f a ≤ f b := by
  classical
  let _ := Fintype.ofFinite T
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image univ f univ_nonempty
  exact ⟨a, fun b => ha b (mem_univ _)⟩

def nearest (C : Submodule Bit (Word n)) (μ : PMF (Fin n)) (x : Word n) : C :=
  (bestExists (fun a : C => distPMF μ x a.val)).choose

theorem nearest_le (C : Submodule Bit (Word n)) (μ : PMF (Fin n)) (x : Word n) (a : C) :
    distPMF μ x (nearest C μ x).val ≤ distPMF μ x a.val :=
  (bestExists (fun a : C => distPMF μ x a.val)).choose_spec a

def inputDistance (C : Submodule Bit (Word n)) (μ : PMF (Fin n)) (x : Word n) : ℝ :=
  distPMF μ x (nearest C μ x).val

def nearestView (V : Views k R) (r : R) (x : Word (V.width r)) : V.legal r :=
  (bestExists (fun y : V.legal r => distView V r x y.val)).choose

def viewDistance (V : Views k R) (r : R) (x : Word (V.width r)) : ℝ :=
  distView V r x (nearestView V r x).val

omit [Fintype R] in
theorem viewDistance_le (V : Views k R) (r : R) (x : Word (V.width r)) (y : V.legal r) :
    viewDistance V r x ≤ distView V r x y.val :=
  (bestExists (fun y : V.legal r => distView V r x y.val)).choose_spec y

/-- The classical proximity theorem's exact mathematical interface.
The robust conclusion here is not part of the definition of an arbitrary
view family. -/
def Robust (V : Views k R) (p : PMF R) (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (input : Fin n → Fin k) (K : ℝ) : Prop :=
  ∀ table : Word k,
    inputDistance C μ (table ∘ input) ≤ K * bitRealExpect p
      (fun r => viewDistance V r (restrict V r table))

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeView
