module

public import Papers.LowTotalDegree.BCSHalting.VerifierWireFormat
public import Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianCodes
import Mathlib.Tactic

/-! Disjoint integer question names and exact integer weights for the
rational serialized game. Each row contributes all three slot coins. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TaggedRawVerifierWeights

open VerifierWireFormat PrimitiveGaussianCodes
open scoped BigOperators

abbrev EncodedRow := EquationKey × RatCode

def decode (r : EncodedRow) : WireRow :=
  ⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, ratValue r.2⟩

def rowTag (e : EquationKey) : ℕ := 2 * Encodable.encode e
def varTag (v : ℕ) : ℕ := 2 * v + 1

theorem rowTag_injective : Function.Injective rowTag := by
  intro e f h
  apply Encodable.encode_injective
  unfold rowTag at h
  omega

theorem varTag_injective : Function.Injective varTag := by
  intro v w h
  unfold varTag at h
  omega

theorem rowTag_ne_varTag (e : EquationKey) (v : ℕ) : rowTag e ≠ varTag v := by
  unfold rowTag varTag
  omega

def commonDen (L : List EncodedRow) : ℕ := (L.map (denominator ∘ Prod.snd)).prod

theorem commonDen_pos (L : List EncodedRow) : 0 < commonDen L := by
  unfold commonDen
  induction L with
  | nil => decide
  | cons r t ih =>
    simpa only [List.map_cons, List.prod_cons, Function.comp_apply, Prod.snd] using Nat.mul_pos
      (show 0 < denominator r.2 by simp [denominator]) ih

theorem denominator_dvd (L : List EncodedRow) {r : EncodedRow} (hr : r ∈ L) :
    denominator r.2 ∣ commonDen L :=
  List.dvd_prod (List.mem_map_of_mem hr)

def scaledMass (d : ℕ) (p : RatCode) : ℕ :=
  d / denominator p * (p.1 - p.2.1)

theorem cast_scaledMass (d : ℕ) (p : RatCode) (hd : denominator p ∣ d)
    (hp : p.2.1 ≤ p.1) : (scaledMass d p : ℚ) = (d : ℚ) * ratValue p := by
  have he : ((d / denominator p : ℕ) : ℚ) = (d : ℚ) / denominator p := by
    have hne : (denominator p : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by unfold denominator; omega)
    exact (eq_div_iff hne).mpr (by exact_mod_cast Nat.div_mul_cancel hd)
  rw [scaledMass, Nat.cast_mul, he, Nat.cast_sub hp, ratValue]
  ring

def rowWeight (d : ℕ) (r : EncodedRow) (p q : ℕ) : ℕ :=
  ∑ i : Fin 3, if rowTag r.1 = p ∧ varTag ((decode r).atSlot i) = q then scaledMass d r.2 else 0

def weight (d : ℕ) (L : List EncodedRow) (p q : ℕ) : ℕ :=
  (L.map (fun r => rowWeight d r p q)).sum

theorem rowWeight_diagonal (d : ℕ) (r : EncodedRow) (p : ℕ) : rowWeight d r p p = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right fun ⟨h₁, h₂⟩ => rowTag_ne_varTag r.1 ((decode r).atSlot i) (h₁.trans h₂.symm)

theorem weight_diagonal (d : ℕ) (L : List EncodedRow) (p : ℕ) : weight d L p p = 0 := by
  induction L with
  | nil => rfl
  | cons r t ih => simpa only [weight, List.map_cons, List.sum_cons, rowWeight_diagonal, zero_add]
      using ih

theorem cast_rowWeight_at (d : ℕ) (r : EncodedRow) (e : EquationKey) (v : ℕ)
    (hd : denominator r.2 ∣ d) (hr : r.2.2.1 ≤ r.2.1) :
    (rowWeight d r (rowTag e) (varTag v) : ℚ) =
      (3 * d : ℚ) * ∑ i : Fin 3,
        if (decode r).key = e ∧ (decode r).atSlot i = v then (decode r).mass / 3 else 0 := by
  rw [rowWeight, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hKey : (decode r).key = r.1 := by cases r; rfl
  simp only [hKey, rowTag_injective.eq_iff, varTag_injective.eq_iff]
  split_ifs
  · change (scaledMass d r.2 : ℚ) = 3 * d * (ratValue r.2 / 3)
    rw [cast_scaledMass d r.2 hd hr]
    ring
  · simp

theorem cast_weight_at (d : ℕ) (L : List EncodedRow) (e : EquationKey) (v : ℕ)
    (hd : ∀ r ∈ L, denominator r.2 ∣ d) (hL : ∀ r ∈ L, r.2.2.1 ≤ r.2.1) :
    (weight d L (rowTag e) (varTag v) : ℚ) =
      (3 * d : ℚ) * wireWeight (L.map decode) e v := by
  induction L with
  | nil => simp [weight, wireWeight]
  | cons r t ih =>
    have hR := cast_rowWeight_at d r e v (hd r List.mem_cons_self) (hL r List.mem_cons_self)
    have ht := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
      (fun a ha => hL a (List.mem_cons_of_mem _ ha))
    change ((rowWeight d r (rowTag e) (varTag v) + weight d t (rowTag e) (varTag v) : ℕ) : ℚ) =
      (3 * d : ℚ) * ((∑ i : Fin 3, if (decode r).key = e ∧ (decode r).atSlot i = v
        then (decode r).mass / 3 else 0) + wireWeight (t.map decode) e v)
    rw [Nat.cast_add, hR, ht, mul_add]

theorem normalized_weight_at (L : List EncodedRow) (e : EquationKey) (v : ℕ)
    (hL : ∀ r ∈ L, r.2.2.1 ≤ r.2.1) :
    (weight (commonDen L) L (rowTag e) (varTag v) : ℚ) / (3 * commonDen L) =
      wireWeight (L.map decode) e v := by
  rw [cast_weight_at (commonDen L) L e v (fun _ => denominator_dvd L) hL]
  have hn : (commonDen L : ℚ) ≠ 0 := by exact_mod_cast (commonDen_pos L).ne'
  field_simp

end Papers.LowTotalDegree.BCSHalting.TaggedRawVerifierWeights
