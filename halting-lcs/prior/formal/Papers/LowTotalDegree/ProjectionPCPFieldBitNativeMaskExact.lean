module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCoordinateCodec
public import Papers.LowTotalDegree.ProjectionPCPShortNativeBranch
public import Papers.LowTotalDegree.ProjectionPCPShortOccurrence
import Mathlib.Tactic

/-! The native nonzero-mask and partner lists are exact ordered
enumerations up to permutation of the manuscript's finite samplers. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskExact

open Finset Papers.LowTotalDegree.Tuple BCSHalting.RecoveryPuncturedDesign
open ProjectionPCPFieldBitDraw ProjectionPCPFieldBitNativeCoordinateCodec
open ProjectionPCPFieldBitNativeMaskCodec ProjectionPCPFieldBitNativeMaskWords
open ProjectionPCPFieldBitNativeFieldLabel ProjectionPCPShortNativeBranch
open ProjectionPCPShortOccurrence

local notation "Bit" => ZMod 2

private theorem ofFn_bits_surj {I : Type} {d : ℕ} (e : I ≃ Fin d)
    (w : List Bool) (h : w.length = d) :
    ∃ v : I → Bit, List.ofFn (fun i => nativeFieldBit (v (e.symm i))) = w := by
  let v : I → Bit := fun a => binaryBit.symm (w[(e a).val]'(h ▸ (e a).isLt))
  refine ⟨v, List.ext_getElem (by simp [h]) ?_⟩
  intro j hj hj'
  rw [List.getElem_ofFn]
  change binaryBit (binaryBit.symm (w[(e (e.symm ⟨j, h ▸ hj'⟩)).val]'_)) = w[j]
  simp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ s k : ℕ}

theorem bob_width_card (b : ProjectionPCPFieldSampler.BobQuestion F m ℓ s) :
    Fintype.card (Width k (.inr b)) = k := by
  change Fintype.card (Fin k) = k
  exact Fintype.card_fin k

theorem maskWire_length (i : Name F m ℓ s) (v : Width k i → Bit) :
    (maskWire i v).length = Fintype.card (Width k i) := by
  cases i with
  | inl a =>
    rw [width_card]
    exact packedMask_length v
  | inr b => rw [bob_width_card]; exact List.length_ofFn

theorem maskWire_zero (i : Name F m ℓ s) :
    maskWire (k := k) i 0 = List.replicate (Fintype.card (Width k i)) false := by
  cases i with
  | inl a =>
    rw [width_card]
    change List.ofFn (fun _ : Fin ((allowedDegree a + 1) * k + auxCount a) =>
      nativeFieldBit (0 : Bit)) = _
    rw [List.ofFn_const]
    rfl
  | inr b =>
    rw [bob_width_card]
    change List.ofFn (fun _ : Fin k => nativeFieldBit (0 : Bit)) = _
    rw [List.ofFn_const]
    rfl

theorem maskWire_surj (i : Name F m ℓ s) (w : List Bool)
    (hw : w.length = Fintype.card (Width k i)) :
    ∃ v : Width k i → Bit, maskWire i v = w := by
  cases i with
  | inl a =>
    rw [width_card] at hw
    exact ofFn_bits_surj (indexOrder (allowedDegree a) k (auxCount a)) w hw
  | inr b =>
    rw [bob_width_card] at hw
    exact ofFn_bits_surj (Equiv.refl (Fin k)) w hw

theorem maskWords_perm (n : ℕ) (i : Name F m ℓ s)
    (h : 2 ^ Fintype.card (Width k i) ≤ nativeLayoutFieldBudget (maskBudget n)) :
    (maskWords (n, Fintype.card (Width k i))).Perm
      ((Finset.univ : Finset (Point (Width k i) Bit)).toList.map (fun r => maskWire i r.val)) := by
  have hInj : Function.Injective (fun r : Point (Width k i) Bit => maskWire i r.val) :=
    fun a b he => Subtype.ext (maskWire_injective i he)
  apply (List.perm_ext_iff_of_nodup (maskWords_nodup _)
    ((Finset.nodup_toList _).map hInj)).mpr
  intro w
  rw [maskWords_mem (n, Fintype.card (Width k i)) h]
  constructor
  · rintro ⟨hl, hn⟩
    obtain ⟨v, rfl⟩ := maskWire_surj i w hl
    have hv : v ≠ 0 := fun he => hn (he.symm ▸ maskWire_zero i)
    exact List.mem_map.mpr ⟨⟨v, hv⟩, by simp, rfl⟩
  · intro hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    refine ⟨maskWire_length i _, fun he => v.property ?_⟩
    exact maskWire_injective i (he.trans (maskWire_zero i).symm)

theorem maskWords_length (n : ℕ) (i : Name F m ℓ s)
    (h : 2 ^ Fintype.card (Width k i) ≤ nativeLayoutFieldBudget (maskBudget n)) :
    (maskWords (n, Fintype.card (Width k i))).length = Fintype.card (Point (Width k i) Bit) := by
  simpa using (maskWords_perm (k := k) n i h).length_eq

theorem partnerWords_perm (n : ℕ) (i : Name F m ℓ s) (r : Point (Width k i) Bit)
    (h : 2 ^ Fintype.card (Width k i) ≤ nativeLayoutFieldBudget (maskBudget n)) :
    (partnerWords (n, maskWire i r.val)).Perm
      ((Finset.univ : Finset (Partner r)).toList.map (fun t => maskWire i t.val.val)) := by
  have hInj : Function.Injective (fun t : Partner r => maskWire i t.val.val) :=
    fun a b he => Subtype.ext (Subtype.ext (maskWire_injective i he))
  apply (List.perm_ext_iff_of_nodup (partnerWords_nodup _)
    ((Finset.nodup_toList _).map hInj)).mpr
  intro w
  rw [partnerWords_mem (n, maskWire i r.val) (by simpa only [maskWire_length] using h),
    maskWire_length]
  constructor
  · rintro ⟨hl, hn, hr⟩
    obtain ⟨v, rfl⟩ := maskWire_surj i w hl
    have hv : v ≠ 0 := fun he => hn (he.symm ▸ maskWire_zero i)
    let t : Point (Width k i) Bit := ⟨v, hv⟩
    have ht : t ≠ r := fun he => hr (congrArg (fun z => maskWire i z.val) he)
    exact List.mem_map.mpr ⟨⟨t, ht⟩, by simp, rfl⟩
  · intro hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    refine ⟨maskWire_length i _, fun he => v.val.property ?_, fun he => v.property ?_⟩
    · exact maskWire_injective i (he.trans (maskWire_zero i).symm)
    · exact Subtype.ext (maskWire_injective i he)

theorem partnerWords_length (n : ℕ) (i : Name F m ℓ s) (r : Point (Width k i) Bit)
    (h : 2 ^ Fintype.card (Width k i) ≤ nativeLayoutFieldBudget (maskBudget n)) :
    (partnerWords (n, maskWire i r.val)).length = Fintype.card (Partner r) := by
  simpa using (partnerWords_perm n i r h).length_eq

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskExact
