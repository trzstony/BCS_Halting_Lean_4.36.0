module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulus
public import Papers.LowTotalDegree.ProjectionPCPChosenParameters
import Mathlib.Tactic

/-! The selected executable modulus really gives a field of the field
degree selected by the short projection verifier, with no lookup table. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulusCorrect

open Polynomial Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeModulus

private theorem has_modulus {k : ℕ} (hk : 0 < k) :
    ∃ p : Polynomial (ZMod 2), p.Monic ∧ Irreducible p ∧ p.natDegree = k := by
  let P := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 k)
  have hDim : P.dim = k := by
    calc
      _ = Fintype.card (Fin P.dim) := (Fintype.card_fin _).symm
      _ = Module.finrank (ZMod 2) (GaloisField 2 k) :=
        (Module.finrank_eq_card_basis P.basis).symm
      _ = _ := GaloisField.finrank 2 (Nat.ne_of_gt hk)
  exact ⟨_, minpoly.monic P.isIntegral_gen, minpoly.irreducible P.isIntegral_gen,
    P.natDegree_minpoly.trans hDim⟩

private theorem search_modulus_leading {k : ℕ} {v : Vector (ZMod 2) (k + 1)}
    (h : searchBinaryModulus k = some v) : v.get (Fin.last k) = 1 := by
  unfold searchBinaryModulus at h
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  exact Vector.getElem_push_eq

theorem search_modulus_complete {k : ℕ} (hk : 0 < k) :
    ∃ v, searchBinaryModulus k = some v := by
  obtain ⟨p, hm, hi, hd⟩ := has_modulus hk
  cases hh : searchBinaryModulus k with
  | some v => exact ⟨v, rfl⟩
  | none =>
    let w : Vector (ZMod 2) k := Vector.ofFn fun j => p.coeff j
    have hw : (w.push (1 : ZMod 2)).get (Fin.last k) = 1 := Vector.getElem_push_eq
    have hP : polynomialFromWire (w.push 1).get = p := by
      rw [polynomialFromWire_push_one]
      have he : w.get = fun j : Fin k => p.coeff j := by
        funext j
        change (Vector.ofFn (fun j : Fin k => p.coeff j.val))[j.val] = _
        exact Vector.getElem_ofFn j.isLt
      rw [he]
      subst k
      exact monicBinaryCandidate_surjective hm
    have hmem : w.push 1 ∈ (binaryTailVectors k).map (fun v => v.push 1) :=
      List.mem_map.mpr ⟨w, binaryTailVectors_complete k w, rfl⟩
    have hn := (List.find?_eq_none.mp hh) _ hmem
    have hr := (checkBinaryModulus_exact hk _ hw).mpr (hP.symm ▸ hi)
    exact (hn hr).elim

theorem chosenModulus_is_field {n : ℕ} (hn : 2 < n) :
    ∃ v : Vector (ZMod 2) (fieldBits n + 1),
      chosenModulus n = some (residueBoolWord v) ∧
      (polynomialFromWire v.get).Monic ∧ Irreducible (polynomialFromWire v.get) ∧
      (polynomialFromWire v.get).natDegree = fieldBits n ∧ v.get (Fin.last (fieldBits n)) = 1 := by
  have hk : 0 < fieldBits n := (by decide : 0 < 2).trans_le
    (ProjectionPCPChosenParameters.bits_two n)
  obtain ⟨v, hv⟩ := search_modulus_complete hk
  obtain ⟨hm, hi, hd⟩ := searchBinaryModulus_sound hk hv
  refine ⟨v, ?_, hm, hi, hd, search_modulus_leading hv⟩
  rw [chosenModulus_counted hn, chargedSearchModulus_exact, hv]
  rfl

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulusCorrect
