module

public import Papers.LowTotalDegree.TupleCircuitPolynomial
public import Papers.LowTotalDegree.TupleHiddenVariables
import Mathlib.Tactic

/-! Acceptance identity of the five-prediction verifier. The certificate is complete
for satisfying Boolean arrays and sound for tuples whose first five polynomials
use only their prescribed address blocks. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial Cslib.BitString DiagonalSampling

variable {I : Type*} {F : Type} [Field F] {s d : ℕ}

local notation "P" => MvPolynomial I F

/-- Projection onto five address blocks, and the wire for each desired literal. -/
structure FiveLayout (I : Type*) where
  width : Fin 5 → ℕ
  address : (i : Fin 5) → Fin (width i) → I
  literal : Fin 5 → I

def FiveLayout.Arrays (L : FiveLayout I) := (i : Fin 5) → (Fin (L.width i) → Bool) → Bool

def FiveLayout.satisfies (L : FiveLayout I) (G : CircuitCheck I s) (a : L.Arrays) : Prop :=
  ∀ z : I → Bool, G.accepts z → ∃ i, a i (z ∘ L.address i) = z (L.literal i)

/-- The array is encoded as the multilinear extension on its own block. -/
noncomputable def FiveLayout.encodeArray (L : FiveLayout I) (a : L.Arrays) (i : Fin 5) : P :=
  rename (L.address i) (multilinearExtension fun y => bitVal F (a i y))

theorem FiveLayout.encodeArray_degree (L : FiveLayout I) (a : L.Arrays) (i : Fin 5) :
    (L.encodeArray a i : P).totalDegree ≤ L.width i := by
  exact (totalDegree_rename_le _ _).trans (by
    simpa only [Fintype.card_fin] using totalDegree_multilinearExtension_le
      (R := F) (fun y : Fin (L.width i) → Bool => bitVal F (a i y)))

theorem FiveLayout.eval_encodeArray (L : FiveLayout I) (a : L.Arrays) (i : Fin 5)
    (z : I → Bool) : eval (bitPoint z) (L.encodeArray a i : P) =
      bitVal F (a i (z ∘ L.address i)) := by
  rw [FiveLayout.encodeArray, eval_rename, show ((bitPoint z : I → F) ∘ L.address i) =
    bitPoint (z ∘ L.address i) from rfl, eval_multilinearExtension]

/-- The tested identity's left hand side. -/
noncomputable def FiveLayout.identityLeft (L : FiveLayout I) (G : CircuitCheck I s)
    (g : Fin 5 → P) : P :=
  G.acceptPoly * ∏ i, (g i - X (L.literal i))

theorem FiveLayout.identityLeft_degree (L : FiveLayout I) (G : CircuitCheck I s)
    (g : Fin 5 → P) (D : Fin 5 → ℕ) (h₁ : ∀ i, 1 ≤ D i) (hd : ∀ i, (g i).totalDegree ≤ D i) :
    (L.identityLeft G g).totalDegree ≤ 3 * s + 1 + ∑ i, D i := by
  unfold FiveLayout.identityLeft
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (G.acceptPoly_degree (F := F)) ?_)
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
  exact (totalDegree_sub _ _).trans (max_le (hd i) (by simpa only [totalDegree_X] using h₁ i))

/-- The tested identity's right hand side. -/
noncomputable def certificateRight [Fintype I] (c : I → P) : P := ∑ i, c i * booleanGenerator i

theorem certificateRight_degree [Fintype I] (c : I → P) (hc : ∀ i, (c i).totalDegree ≤ d) :
    (certificateRight c).totalDegree ≤ d + 2 := by
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hc i) (booleanGenerator_degree i)))

@[simp] theorem eval_certificateRight [Fintype I] (c : I → P) (z : I → Bool) :
    eval (bitPoint z) (certificateRight c) = 0 := by
  simp [certificateRight, eval_booleanGenerator_cube]

/-- The same polynomial-size degree budget as in the manuscript. -/
theorem FiveLayout.completeness_degree (L : FiveLayout I) (s : ℕ) :
    3 * s + 1 + (∑ i, L.width i) ≤ 4 * ((∑ i, L.width i) + 5 + s) := by omega

/-- A genuine satisfying assignment yields all its required bounded cofactors.
The submitted array polynomials are the actual multilinear extensions. -/
theorem FiveLayout.acceptance_certificate [Fintype I] (L : FiveLayout I) (G : CircuitCheck I s)
    (a : L.Arrays) (ha : L.satisfies G a) (hwidth : ∀ i, 1 ≤ L.width i)
    (hd : 3 * s + 1 + ∑ i, L.width i ≤ d) :
    ∃ c : I → P, (∀ i, (c i).totalDegree ≤ d) ∧
      L.identityLeft G (L.encodeArray a) = certificateRight c := by
  have hcub (z : I → Bool) : eval (bitPoint z) (L.identityLeft G (L.encodeArray a) : P) = 0 := by
    classical
    simp only [FiveLayout.identityLeft, map_mul, map_prod, G.eval_acceptPoly]
    by_cases hz : G.accepts z
    · obtain ⟨i, hi⟩ := ha z hz
      rw [prod_eq_zero (mem_univ i), mul_zero]
      simp [L.eval_encodeArray, hi]
    · simp [hz]
  obtain ⟨c, hc, _, he⟩ := boolean_cube_certificate _ hcub
  exact ⟨c, fun i => (hc i).trans ((L.identityLeft_degree G _ L.width hwidth
    (L.encodeArray_degree a)).trans hd), he⟩

/-- Rounding arbitrary field values to bits, without changing Boolean values. -/
noncomputable def roundBit (x : F) : Bool := by
  classical
  exact decide (x = 1)

@[simp] theorem roundBit_bitVal (b : Bool) : roundBit (bitVal F b) = b := by
  cases b <;> simp [roundBit]

/-- The arrays read out of the five block-restricted polynomials. -/
noncomputable def FiveLayout.decodeArrays (L : FiveLayout I)
    (g : (i : Fin 5) → MvPolynomial (Fin (L.width i)) F) : L.Arrays :=
  fun i y => roundBit (eval (bitPoint y) (g i))

/-- Every valid identity gives an assignment satisfying every selected clause.
A non-Boolean field entry cannot erase a witnessed literal when rounded. -/
theorem FiveLayout.satisfies_of_identity [Fintype I] (L : FiveLayout I) (G : CircuitCheck I s)
    (g : (i : Fin 5) → MvPolynomial (Fin (L.width i)) F) (c : I → P)
    (hid : L.identityLeft G (fun i => rename (L.address i) (g i)) = certificateRight c) :
    L.satisfies G (L.decodeArrays g) := by
  classical
  intro z hz
  have hh := congrArg (eval (bitPoint z)) hid
  simp only [FiveLayout.identityLeft, map_mul, G.eval_acceptPoly, hz, ite_true, one_mul,
    map_prod, eval_certificateRight] at hh
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hh
  rw [map_sub, sub_eq_zero, eval_X, eval_rename, show ((bitPoint z : I → F) ∘ L.address i) =
    bitPoint (z ∘ L.address i) from rfl] at hi
  refine ⟨i, ?_⟩
  rw [FiveLayout.decodeArrays, hi]
  exact roundBit_bitVal (z (L.literal i))

open scoped Classical in
private theorem indicator_complement {X : Type*} {S : Finset X} (hs : S.Nonempty) (b : X → Prop) :
    avg S (fun x => if b x then 1 else 0) + avg S (fun x => if ¬b x then 1 else 0) = 1 := by
  rw [← avg_add]
  have h : (fun x => (if b x then (1 : ℝ) else 0) + (if ¬b x then 1 else 0)) =
      (fun _ : X => (1 : ℝ)) := by
    funext x
    by_cases e : b x <;> simp [e]
  rw [h, avg_const hs]

open scoped Classical in
private theorem root_detection_half [Fintype F] {m t : ℕ} (p : MvPolynomial (Fin m) F)
    (hp : p ≠ 0) (hd : p.totalDegree ≤ t) (hq : 2 * t ≤ Fintype.card F) :
    (1 : ℝ) / 2 ≤ avg univ (fun x : Fin m → F => if eval x p ≠ 0 then 1 else 0) := by
  have hq0 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq' : ((2 * t : ℕ) : ℝ) ≤ Fintype.card F := Nat.cast_le.mpr hq
  push_cast at hq'
  have hd' : (p.totalDegree : ℝ) ≤ t := Nat.cast_le.mpr hd
  have hu : avg univ (fun x : Fin m → F => if eval x p = 0 then 1 else 0) ≤ 1 / 2 :=
    (roots_avg_le hp).trans ((div_le_iff₀ hq0).mpr (by linarith only [hq', hd']))
  have he := indicator_complement univ_nonempty (fun x : Fin m → F => eval x p = 0)
  linarith only [hu, he]

open scoped Classical in
/-- A false polynomial identity cannot pass at more than half of the uniform points
under the field-size condition used by the construction. -/
theorem FiveLayout.bad_identity_detection [Fintype F] {m : ℕ} (L : FiveLayout (Fin m))
    (G : CircuitCheck (Fin m) s) (g : Fin 5 → MvPolynomial (Fin m) F)
    (c : Fin m → MvPolynomial (Fin m) F)
    (h₁ : 1 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hc : ∀ j, (c j).totalDegree ≤ d)
    (hq : 2 * (3 * s + 3 + 5 * d) ≤ Fintype.card F)
    (hne : L.identityLeft G g ≠ certificateRight c) :
    (1 : ℝ) / 2 ≤ avg univ (fun x : Fin m → F =>
      if eval x (L.identityLeft G g) ≠ eval x (certificateRight c) then 1 else 0) := by
  classical
  let p := L.identityLeft G g - certificateRight c
  have hp : p ≠ 0 := sub_ne_zero.mpr hne
  have hl0 := L.identityLeft_degree G g (fun _ => d) (fun _ => h₁) hg
  have hl : (L.identityLeft G g).totalDegree ≤ 3 * s + 1 + 5 * d := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hl0
  have hdeg : p.totalDegree ≤ 3 * s + 3 + 5 * d :=
    (totalDegree_sub _ _).trans (max_le (hl.trans (by omega))
      ((certificateRight_degree c hc).trans (by omega)))
  simpa only [p, map_sub, sub_ne_zero] using root_detection_half p hp hdeg hq

end Papers.LowTotalDegree.Tuple
