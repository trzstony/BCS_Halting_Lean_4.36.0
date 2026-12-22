import NativeCoefficientRows
import NativeWordBasis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.FieldTheory.Finite.GaloisField

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-! The native detector picks the exact same seed law as `fromBasis`,
provided it is interpreted in the explicit basis used by the emitter.
The searched modulus need not be definitionally the abstract GaloisField:
the seed bijection transports the point and the full coefficient dual. -/

namespace HaltingLCS.NativeDetectorFidelity

noncomputable section

open Papers.LowTotalDegree.Tuple
open Polynomial
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeCoefficientRows HaltingLCS.DetectingSupport
open HaltingLCS.NativeWordBasis
open Module
open scoped BigOperators

def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem nativeFieldBit_bitZ (b : Bool) : nativeFieldBit (bitZ b) = b := by
  cases b <;> rfl

@[simp] theorem bitZ_nativeFieldBit (a : ZMod 2) : bitZ (nativeFieldBit a) = a := by
  fin_cases a <;> rfl

theorem bitZ_xor (a b : Bool) : bitZ (Bool.xor a b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

theorem bitZ_and (a b : Bool) : bitZ (a && b) = bitZ a * bitZ b := by
  cases a <;> cases b <;> decide

private theorem bitZ_fold_xor (xs : List Bool) (init : Bool) :
    bitZ (xs.foldl Bool.xor init) = bitZ init + (xs.map bitZ).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons a as h =>
    rw [List.foldl_cons, h, bitZ_xor, List.map_cons, List.sum_cons, add_assoc]

def maskWire {e : ℕ} (u : Fin e → ZMod 2) : List Bool :=
  List.ofFn (fun i => nativeFieldBit (u i))

theorem dot_exact {e : ℕ} (v : Vector (ZMod 2) e) (u : Fin e → ZMod 2) :
    bitZ (Cslib.BitString.listDot (residueBoolWord v) (maskWire u)) =
      ∑ i, v.get i * u i := by
  rw [Cslib.BitString.listDot, bitZ_fold_xor, show bitZ false = 0 by rfl, zero_add]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [maskWire, residueBoolWord, List.length_zipWith]
  · intro i hi hj
    simp only [maskWire, residueBoolWord, List.getElem_map, List.getElem_zipWith, List.getElem_ofFn,
      bitZ_and, Fin.cast_mk]
    exact congrArg₂ (· * ·) (bitZ_nativeFieldBit _) (bitZ_nativeFieldBit _)

abbrev width (d : ℕ) : ℕ := fieldWidth (2 * d)
abbrev Digits (d : ℕ) := Vector (ZMod 2) (width d)
abbrev Mask (d : ℕ) := Fin (width d) → ZMod 2

structure Modulus (d : ℕ) where
  wire : Vector (ZMod 2) (width d + 1)
  exact_wire : (fieldSetup (2 * d)).2.1 = some (residueBoolWord wire)
  monic : (polynomialFromWire wire.get).Monic
  irreducible : Irreducible (polynomialFromWire wire.get)
  deg : (polynomialFromWire wire.get).natDegree = width d

theorem modulus_exists (d : ℕ) : Nonempty (Modulus d) := by
  obtain ⟨w, h, hm, hi, hd⟩ := fieldSetup_correct (2 * d)
  exact ⟨⟨w, h, hm, hi, hd⟩⟩

theorem width_eq {d : ℕ} (hd : 0 < d) : width d = DetectingSupport.fieldExponent d := by
  unfold width fieldWidth DetectingSupport.fieldExponent
  rw [max_eq_right (by omega : 2 ≤ 2*d)]

section Field

variable {d : ℕ} (m : Modulus d)
abbrev Residue := AdjoinRoot (polynomialFromWire m.wire.get)

local instance : Fact (Irreducible (polynomialFromWire m.wire.get)) := ⟨m.irreducible⟩

theorem modulus_degree :
    (polynomialFromWire m.wire.get).degree = width d :=
  (degree_eq_natDegree m.monic.ne_zero).trans (congrArg _ m.deg)

theorem modulus_leading : m.wire.get (Fin.last (width d)) = 1 := by
  have h := m.monic.coeff_natDegree
  rw [m.deg, polynomialFromWire_coeff, wireCoeff, dite_eq_left (Nat.lt_succ_self _)] at h
  exact h

noncomputable def digitEquiv : Digits d ≃ Residue m :=
  Equiv.ofBijective (residueDecode m.wire)
    ⟨residueDecode_injective m.wire (modulus_degree m),
      residueDecode_surjective m.wire m.monic (modulus_degree m)⟩

noncomputable def residueBasis : Basis (Fin (width d)) (ZMod 2) (Residue m) :=
  (AdjoinRoot.powerBasisAux' m.monic).reindex (finCongr m.deg)

theorem residueBasis_repr (v : Digits d) (i : Fin (width d)) :
    (residueBasis m).repr (residueDecode m.wire v) i = v.get i := by
  have hdeg := residuePolynomial_degree v
  simp only [residueBasis, Basis.repr_reindex_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    residueDecode, AdjoinRoot.modByMonicHom_mk]
  rw [(modByMonic_eq_self_iff m.monic).mpr (by simpa only [modulus_degree m] using hdeg),
    residuePolynomial_coeff, residueCoeff]
  have hi : ((finCongr m.deg).symm i).val < width d := i.isLt
  rw [dite_eq_left hi]
  rfl

local instance : Fintype (Residue m) :=
  Fintype.ofEquiv _ (residueBasis m).equivFun.symm.toEquiv

theorem residue_card {d : ℕ} (m : Modulus d) :
    Fintype.card (Residue m) = 2 ^ width d := by
  rw [Fintype.card_congr (residueBasis m).equivFun.toEquiv]
  simp

noncomputable def fieldIso (hd : 0 < d) : Residue m ≃ₐ[ZMod 2] CanonicalField d :=
  GaloisField.algEquivGaloisFieldOfFintype 2 (DetectingSupport.fieldExponent d)
    (by rw [residue_card m, width_eq hd])

noncomputable def dualIso : Mask d ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Residue m) :=
  (residueBasis m).dualBasis.equivFun.symm

theorem dualIso_apply (u : Mask d) (v : Digits d) :
    dualIso m u (residueDecode m.wire v) = ∑ i, v.get i * u i := by
  simp only [dualIso, Basis.equivFun_symm_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Basis.dualBasis_apply, residueBasis_repr, smul_eq_mul, mul_comm]

noncomputable def maskIso (hd : 0 < d) : Mask d ≃ CanonicalField d :=
  ((dualIso m).trans
    (((fieldIso m hd).toLinearEquiv.arrowCongr (LinearEquiv.refl (ZMod 2) (ZMod 2))).trans
      traceDual.symm)).toEquiv

noncomputable def seedIso (hd : 0 < d) :
    Digits d × Mask d ≃ CanonicalField d × CanonicalField d :=
  Equiv.prodCongr ((digitEquiv m).trans (fieldIso m hd).toEquiv) (maskIso m hd)

theorem power_decode (t : Digits d) (j : ℕ) :
    residueDecode m.wire (residuePower m.wire t j) = residueDecode m.wire t ^ j := by
  induction j with
  | zero => exact residueOne_decode m.wire (fieldWidth_pos (2*d))
  | succ j ih =>
    rw [residuePower, Function.iterate_succ_apply', residueMul_decode m.wire _ _
      (modulus_leading m) m.monic (modulus_degree m)]
    exact congrArg (fun x => x * residueDecode m.wire t) ih

theorem seed_eval (hd : 0 < d) (t : Digits d) (u : Mask d) (i : Fin d) :
    sampleField d (seedIso m hd (t,u)) i =
      bitZ (Cslib.BitString.listDot
        (residueBoolWord (residuePower m.wire t i.val)) (maskWire u)) := by
  rw [dot_exact]
  change traceDual (traceDual.symm
    ((fieldIso m hd).toLinearEquiv.arrowCongr (LinearEquiv.refl (ZMod 2) (ZMod 2)) (dualIso m u)))
    ((fieldIso m hd (residueDecode m.wire t)) ^ i.val) = _
  rw [LinearEquiv.apply_symm_apply, ← map_pow, ← power_decode m]
  simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply]
  change dualIso m u ((fieldIso m hd).symm
    (fieldIso m hd (residueDecode m.wire (residuePower m.wire t i.val)))) = _
  rw [AlgEquiv.symm_apply_apply, dualIso_apply]

theorem native_row_exact (hd : 0 < d) (t : Digits d) (u : Mask d) :
    row d [residueBoolWord t, maskWire u] =
      List.ofFn (fun i => nativeFieldBit (sampleField d (seedIso m hd (t,u)) i)) := by
  rw [row_with_modulus m.wire m.exact_wire]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, seed_eval, nativeFieldBit_bitZ]

def nativeSeed (z : Digits d × Mask d) : Seed :=
  [residueBoolWord z.1, maskWire z.2]

theorem nativeSeed_injective (d : ℕ) : Function.Injective (nativeSeed (d := d)) := by
  rintro ⟨t,u⟩ ⟨t',u'⟩ h
  have ht : residueBoolWord t = residueBoolWord t' := (List.cons.inj h).1
  have hu : maskWire u = maskWire u' := (List.cons.inj (List.cons.inj h).2).1
  have ht' := List.ofFn_injective ht
  have hu' := List.ofFn_injective hu
  apply Prod.ext
  · apply Vector.ext
    intro i hi
    change t.get ⟨i, hi⟩ = t'.get ⟨i, hi⟩
    have hti := congrArg bitZ (congrFun ht' ⟨i, hi⟩)
    change bitZ (nativeFieldBit (t.get ⟨i, hi⟩)) =
      bitZ (nativeFieldBit (t'.get ⟨i, hi⟩)) at hti
    simpa only [bitZ_nativeFieldBit] using hti
  · funext i
    simpa only [bitZ_nativeFieldBit] using congrArg bitZ (congrFun hu' i)

noncomputable def fieldSeedAt (d : ℕ) :
    Fin (Fintype.card (CanonicalField d × CanonicalField d)) ≃
      (CanonicalField d × CanonicalField d) :=
  (Fintype.equivFin _).symm

theorem seed_permutation (hd : 0 < d) :
    (detectorPairs d).Perm
      (List.ofFn fun i => nativeSeed ((seedIso m hd).symm (fieldSeedAt d i))) := by
  let f := fun i => nativeSeed ((seedIso m hd).symm (fieldSeedAt d i))
  change (detectorPairs d).Perm (List.ofFn f)
  have hn : (List.ofFn f).Nodup := List.nodup_ofFn_ofInjective
    ((nativeSeed_injective d).comp ((seedIso m hd).symm.injective.comp (fieldSeedAt d).injective))
  have hsub : List.ofFn f ⊆ detectorPairs d := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    apply detectorPairs_complete hd <;> simp [f, nativeSeed, maskWire, residueBoolWord]
  have hl : (List.ofFn f).length = (detectorPairs d).length := by
    rw [List.length_ofFn, detectorPairs_positive_length hd, canonical_seed_count hd]
    simp only [fieldOrder, fieldSize, width_eq hd]
  obtain ⟨w, hp, hs⟩ := hn.subperm hsub
  have he := hs.eq_of_length (hp.length_eq.trans hl)
  simpa only [he] using hp

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

def interpret (b : Basis (Fin d) (ZMod 2) V) (r : Row) : V :=
  b.equivFun.symm (fun i => bitZ (r.getD i.val false))

theorem interpret_nativeRow (hd : 0 < d) (b : Basis (Fin d) (ZMod 2) V)
    (z : Digits d × Mask d) :
    interpret b (row d (nativeSeed z)) = basisSample b (seedIso m hd z) := by
  rw [nativeSeed, native_row_exact m hd]
  unfold interpret basisSample
  congr 1
  funext i
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]
  simp only [bitZ_nativeFieldBit, Fin.cast_mk]

theorem sample_permutation (hd : 0 < d) (b : Basis (Fin d) (ZMod 2) V) :
    ((rows d).map (interpret b)).Perm
      (List.ofFn fun i => basisSample b (fieldSeedAt d i)) := by
  obtain ⟨m⟩ := modulus_exists d
  have h := (seed_permutation m hd).map (interpret b ∘ row d)
  simp only [List.map_ofFn, Function.comp_def, interpret_nativeRow m hd,
    Equiv.apply_symm_apply] at h
  simpa only [rows, List.map_map, Function.comp_def] using h

end Field

end

end HaltingLCS.NativeDetectorFidelity

#print axioms HaltingLCS.NativeDetectorFidelity.seed_eval
#print axioms HaltingLCS.NativeDetectorFidelity.native_row_exact
#print axioms HaltingLCS.NativeDetectorFidelity.sample_permutation
