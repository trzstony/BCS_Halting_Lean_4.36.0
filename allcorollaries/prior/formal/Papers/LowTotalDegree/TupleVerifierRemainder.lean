module

public import Papers.LowTotalDegree.TupleVerifierFieldSetup
public import Mathlib.Data.Vector.Basic
import Mathlib.Tactic

/-! Executable dense coefficient elimination for monic remainder. The
computation uses fixed-width coefficient vectors, rather than mathlib's
noncomputable generic polynomial division. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Polynomial

variable {F : Type} [Field F] {k e : ℕ}

/-- Out-of-range coefficients of the wire vector are zero. -/
def wireCoeff (v : Fin (k + 1) → F) (i : ℕ) : F :=
  if hi : i < k + 1 then v ⟨i, hi⟩ else 0

theorem polynomialFromWire_coeff (v : Fin (k + 1) → F) (i : ℕ) :
    (polynomialFromWire v).coeff i = wireCoeff v i := by
  classical
  simp only [polynomialFromWire, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hi : i < k + 1
  · rw [wireCoeff, dite_eq_left hi, sum_eq_single (⟨i, hi⟩ : Fin (k + 1))]
    · simp
    · intro b _ hb
      have hn : i ≠ b.val := fun he => hb (Fin.ext he.symm)
      exact ite_eq_right hn
    · simp
  · rw [wireCoeff, dite_eq_right hi]
    refine sum_eq_zero fun b _ => ite_eq_right ?_
    intro he
    exact hi (he.symm ▸ b.isLt)

/-- Cancel one high coefficient by subtracting a scaled, shifted divisor. -/
def wireCancel (b : Fin (e + 1) → F) (t : ℕ) (ht : e + t < k + 1)
    (v : Fin (k + 1) → F) (i : Fin (k + 1)) : F :=
  v i - if t ≤ i.val then v ⟨e + t, ht⟩ * wireCoeff b (i.val - t) else 0

theorem wireCancel_exact (b : Fin (e + 1) → F) (t : ℕ) (ht : e + t < k + 1)
    (v : Fin (k + 1) → F) :
    polynomialFromWire (wireCancel b t ht v) =
      polynomialFromWire v - C (v ⟨e + t, ht⟩) * polynomialFromWire b * X ^ t := by
  ext i
  rw [coeff_sub, coeff_mul_X_pow']
  simp only [polynomialFromWire_coeff, coeff_C_mul]
  by_cases hi : i < k + 1
  · simp [wireCoeff, hi, wireCancel]
  · have he (hh : t ≤ i) : ¬i - t < e + 1 := by omega
    by_cases hh : t ≤ i <;> simp [wireCoeff, hi, hh, he]

theorem wireCancel_zero_above (b : Fin (e + 1) → F) (t : ℕ) (ht : e + t < k + 1)
    (v : Fin (k + 1) → F) (hm : b ⟨e, Nat.lt_succ_self e⟩ = 1)
    (hz : ∀ i : Fin (k + 1), e + t < i.val → v i = 0) (i : Fin (k + 1)) (hi : e + t ≤ i.val) :
    wireCancel b t ht v i = 0 := by
  have hti : t ≤ i.val := by omega
  by_cases he : i.val = e + t
  · have hi' : i = ⟨e + t, ht⟩ := Fin.ext he
    subst i
    have ht0 : (e + t) - t < e + 1 := by omega
    have hx : (⟨(e + t) - t, ht0⟩ : Fin (e + 1)) = ⟨e, Nat.lt_succ_self e⟩ :=
      Fin.ext (by simp)
    simp only [wireCancel, ite_eq_left hti, wireCoeff, dite_eq_left ht0, hx, hm,
      mul_one, sub_self]
  · have hlt : e + t < i.val := lt_of_le_of_ne hi (Ne.symm he)
    have hno : ¬i.val - t < e + 1 := by omega
    simp [wireCancel, hti, hz i hlt, wireCoeff, hno]

/-- Exactly `t` high positions are canceled, from the highest down to the
first position where the leading divisor coefficient can apply. -/
def wireRemainderLoop (b : Fin (e + 1) → F) :
    (t : ℕ) → e + t ≤ k + 1 → (Fin (k + 1) → F) → (Fin (k + 1) → F)
  | 0, _, v => v
  | t + 1, ht, v =>
    wireRemainderLoop b t (by omega) (wireCancel b t (by omega) v)

theorem wireRemainderLoop_zero (b : Fin (e + 1) → F) (hm : b ⟨e, Nat.lt_succ_self e⟩ = 1)
    (t : ℕ) (ht : e + t ≤ k + 1) (v : Fin (k + 1) → F)
    (hv : ∀ i : Fin (k + 1), e + t ≤ i.val → v i = 0) :
    ∀ i : Fin (k + 1), e ≤ i.val → wireRemainderLoop b t ht v i = 0 := by
  induction t generalizing v with
  | zero => exact hv
  | succ t ih =>
    have hlt : e + t < k + 1 := by omega
    have hz (i : Fin (k + 1)) (hi : e + t < i.val) : v i = 0 := hv i (by omega)
    exact ih (by omega) (wireCancel b t hlt v)
      (fun i hi => wireCancel_zero_above b t hlt v hm hz i hi)

theorem wireRemainderLoop_dvd (b : Fin (e + 1) → F)
    (t : ℕ) (ht : e + t ≤ k + 1) (v : Fin (k + 1) → F) :
    polynomialFromWire b ∣
      polynomialFromWire v - polynomialFromWire (wireRemainderLoop b t ht v) := by
  induction t generalizing v with
  | zero => simp [wireRemainderLoop]
  | succ t ih =>
    have hlt : e + t < k + 1 := by omega
    let w := wireCancel b t hlt v
    have hStep : polynomialFromWire b ∣ polynomialFromWire v - polynomialFromWire w := by
      dsimp only [w]
      rw [wireCancel_exact]
      refine ⟨C (v ⟨e + t, hlt⟩) * X ^ t, ?_⟩
      ring
    have hRest := ih (by omega) w
    have hs := dvd_add hStep hRest
    rw [sub_add_sub_cancel] at hs
    exact hs

/-- The actual bounded-length polynomial remainder using only coefficient
arithmetic. For the chosen binary field setup, instantiate over `ZMod 2`. -/
def wireRemainder (b : Fin (e + 1) → F) (hle : e ≤ k + 1) (v : Fin (k + 1) → F) :
    Fin (k + 1) → F :=
  wireRemainderLoop b (k + 1 - e) (by omega) v

theorem wireRemainder_exact (b : Fin (e + 1) → F) (hle : e ≤ k + 1)
    (hm : b ⟨e, Nat.lt_succ_self e⟩ = 1) (v : Fin (k + 1) → F)
    (hb : (polynomialFromWire b).Monic) (hd : (polynomialFromWire b).degree = e) :
    polynomialFromWire (wireRemainder b hle v) =
      polynomialFromWire v %ₘ polynomialFromWire b := by
  have hv : ∀ i : Fin (k + 1), e + (k + 1 - e) ≤ i.val → v i = 0 :=
    fun i hi => False.elim (by omega)
  have hz := wireRemainderLoop_zero b hm (k + 1 - e) (by omega) v hv
  have hr : (polynomialFromWire (wireRemainder b hle v)).degree < (e : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro n hn
    rw [polynomialFromWire_coeff, wireCoeff]
    split_ifs with hh
    · exact hz ⟨n, hh⟩ hn
    · rfl
  obtain ⟨q, hq⟩ := wireRemainderLoop_dvd b (k + 1 - e) (by omega) v
  exact (div_modByMonic_unique q _ hb
    ⟨by rw [← hq]; simp [wireRemainder], by rwa [hd]⟩).2.symm

/-- Materialize each coefficient array, so later steps do not re-evaluate a
closure for the previous elimination. -/
def vectorRemainderLoop (b : Fin (e + 1) → F) :
    (t : ℕ) → e + t ≤ k + 1 → Vector F (k + 1) → Vector F (k + 1)
  | 0, _, v => v
  | t + 1, ht, v =>
    vectorRemainderLoop b t (by omega) (Vector.ofFn (wireCancel b t (by omega) v.get))

theorem vectorRemainderLoop_exact (b : Fin (e + 1) → F)
    (t : ℕ) (ht : e + t ≤ k + 1) (v : Vector F (k + 1)) :
    (vectorRemainderLoop b t ht v).get = wireRemainderLoop b t ht v.get := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [vectorRemainderLoop, ih, wireRemainderLoop]
    have he : (Vector.ofFn (wireCancel b t (by omega : e + t < k + 1) v.get)).get =
        wireCancel b t (by omega) v.get := by
      funext j
      change (Vector.ofFn (wireCancel b t (by omega : e + t < k + 1) v.get))[j.val] = _
      exact Vector.getElem_ofFn j.isLt
    rw [he]

def vectorRemainder (b : Fin (e + 1) → F) (hle : e ≤ k + 1) (v : Vector F (k + 1)) :
    Vector F (k + 1) :=
  vectorRemainderLoop b (k + 1 - e) (by omega) v

theorem vectorRemainder_exact (b : Fin (e + 1) → F) (hle : e ≤ k + 1)
    (hm : b ⟨e, Nat.lt_succ_self e⟩ = 1) (v : Vector F (k + 1))
    (hb : (polynomialFromWire b).Monic) (hd : (polynomialFromWire b).degree = e) :
    polynomialFromWire (vectorRemainder b hle v).get =
      polynomialFromWire v.get %ₘ polynomialFromWire b := by
  rw [vectorRemainder, vectorRemainderLoop_exact]
  exact wireRemainder_exact b hle hm v.get hb hd

variable [DecidableEq F]

/-- Executable divisibility test for the monic remainders in the binary modulus search. -/
def vectorMonicDivides (b : Fin (e + 1) → F) (hle : e ≤ k + 1) (v : Vector F (k + 1)) : Bool :=
  decide (∀ i : Fin (k + 1), (vectorRemainder b hle v).get i = 0)

theorem vectorMonicDivides_exact (b : Fin (e + 1) → F) (hle : e ≤ k + 1)
    (hm : b ⟨e, Nat.lt_succ_self e⟩ = 1) (v : Vector F (k + 1))
    (hb : (polynomialFromWire b).Monic) (hd : (polynomialFromWire b).degree = e) :
    vectorMonicDivides b hle v = true ↔ polynomialFromWire b ∣ polynomialFromWire v.get := by
  rw [vectorMonicDivides, decide_eq_true_eq, ← modByMonic_eq_zero_iff_dvd hb,
    ← vectorRemainder_exact b hle hm v hb hd]
  constructor
  · intro h
    ext i
    rw [polynomialFromWire_coeff, wireCoeff]
    split_ifs
    · simp only [h, coeff_zero]
    · simp
  · intro h i
    have hh := congrArg (fun p : Polynomial F => p.coeff i.val) h
    simpa only [polynomialFromWire_coeff, wireCoeff, dite_eq_left i.isLt, coeff_zero] using hh

end Papers.LowTotalDegree.Tuple
