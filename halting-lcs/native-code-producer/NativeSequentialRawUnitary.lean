import MIPRE.Foundations.ValueApprox.RE

/-! Exact Gaussian-integer checker for unitary histories. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeSequentialRawUnitary
open MIPRE.ValueApprox Primrec Matrix
open scoped BigOperators

def gramRaw (m : GMat) (d i j : ℕ) : GInt :=
  gsum d fun l => GInt.mul (GInt.conj (entry m l i)) (entry m l j)

def IsUnitaryRaw (m : GMat) (d k : ℕ) : Prop :=
  ∀ i < d, ∀ j < d, GInt.Eq' (gramRaw m d i j)
    (if i = j then GInt.ofNat (k*k) else GInt.zero)

abbrev C := GMat × ℕ × ℕ
abbrev D := (C × ℕ) × ℕ

theorem isUnitaryRaw_rec : PrimrecPred fun c : C => IsUnitaryRaw c.1 c.2.1 c.2.2 := by
  have hM : Primrec (fun c : D × ℕ => c.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hj : Primrec (fun c : D × ℕ => c.1.2) := snd.comp fst
  have hi : Primrec (fun c : D × ℕ => c.1.1.2) := snd.comp (fst.comp fst)
  have hi' : Primrec (fun c : D => c.1.2) := snd.comp fst
  have hk : Primrec (fun c : D => c.1.1.2.2) := snd.comp (snd.comp (fst.comp fst))
  have hd : Primrec (fun c : D => c.1.1.2.1) := fst.comp (snd.comp (fst.comp fst))
  have hg : Primrec fun c : D => gramRaw c.1.1.1 c.1.1.2.1 c.1.2 c.2 :=
    primrec_gsum hd ((GInt.primrec_mul.comp
      (GInt.primrec_conj.comp (primrec_entry.comp (hM.pair (snd.pair hi))))
      (primrec_entry.comp (hM.pair (snd.pair hj)))).to₂)
  have hT := Primrec.ite (Primrec.eq.comp hi' snd)
    (GInt.primrec_ofNat.comp (nat_mul.comp hk hk)) (const GInt.zero)
  have hbody : PrimrecRel fun (c : C × ℕ) (j : ℕ) =>
      GInt.Eq' (gramRaw c.1.1 c.1.2.1 c.2 j)
        (if c.2 = j then GInt.ofNat (c.1.2.2*c.1.2.2) else GInt.zero) :=
    (GInt.primrecRel_eq'.comp hg hT)
  have hi2 := primrecPred_forall_lt (fst.comp (snd.comp fst)) hbody
  exact primrecPred_forall_lt (fst.comp snd) hi2

theorem gram_apply (m : GMat) {d k : ℕ} (i j : Fin d) :
    ((mat m d k)ᴴ * mat m d k) i j = (gramRaw m d i j).toC / (k : ℂ)^2 := by
  rw [gramRaw,toC_gsum_fin]
  simp only [Matrix.mul_apply, conjTranspose_apply, mat, Matrix.of_apply,
    GInt.toC_mul, GInt.toC_conj, star_div₀, star_natCast, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem isUnitaryRaw_iff (m : GMat) {d k : ℕ} (hk : k ≠ 0) :
    IsUnitaryRaw m d k ↔ (mat m d k)ᴴ * mat m d k = 1 := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have key (i j : Fin d) :
      GInt.Eq' (gramRaw m d i j)
        (if (i : ℕ) = j then GInt.ofNat (k*k) else GInt.zero) ↔
      ((mat m d k)ᴴ * mat m d k) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    rw [GInt.eq'_iff, apply_ite GInt.toC, GInt.toC_ofNat, GInt.toC_zero,
      gram_apply, Matrix.one_apply, div_eq_iff (pow_ne_zero _ hk')]
    by_cases he : i = j
    · subst j
      simp [pow_two]
    · have hv : (i : ℕ) ≠ j := fun h => he (Fin.ext h)
      simp [he,hv]
  constructor
  · intro h
    ext i j
    exact (key i j).mp (h i i.2 j j.2)
  · intro h i hi j hj
    exact (key ⟨i,hi⟩ ⟨j,hj⟩).mpr (congrFun (congrFun h _) _)

end HaltingLCS.NativeSequentialRawUnitary
#print axioms HaltingLCS.NativeSequentialRawUnitary.isUnitaryRaw_rec
#print axioms HaltingLCS.NativeSequentialRawUnitary.isUnitaryRaw_iff
