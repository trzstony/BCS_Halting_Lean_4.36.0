module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Data.Nat.Log
public import Papers.LowTotalDegree.Polynomials
import Mathlib.Algebra.BigOperators.Fin

/-! Binary monomial lifting for the inner answers of the CVY bit-reading game.
The statements are polynomial identities, not just identities of functions on a
finite field. The lifting is linear over the coefficient ring. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open scoped BigOperators

/-- The exponent vector of the multilinear monomial encoding a binary exponent. -/
noncomputable def binaryExponents (s n : ℕ) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if n.testBit i.val then 1 else 0

@[simp]
theorem binaryExponents_apply (s n : ℕ) (i : Fin s) :
    binaryExponents s n i = if n.testBit i.val then 1 else 0 :=
  rfl

theorem sum_binary_digits (s n : ℕ) (hn : n < 2 ^ s) :
    (∑ i : Fin s, 2 ^ i.val * binaryExponents s n i) = n := by
  induction s generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this]
  | succ s ih =>
    have hdiv : n / 2 < 2 ^ s :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hn)
    have hlow : (if n.testBit 0 then 1 else 0) = n % 2 := by
      simp only [Nat.testBit_zero, decide_eq_true_eq]
      split <;> omega
    rw [Fin.sum_univ_succ]
    simp only [binaryExponents_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
      Nat.testBit_succ, pow_succ]
    change (if n.testBit 0 then 1 else 0) +
      (∑ i : Fin s, 2 ^ i.val * 2 * (if (n / 2).testBit i.val then 1 else 0)) = n
    rw [hlow]
    have htail :
        (∑ i : Fin s, 2 ^ i.val * 2 * (if (n / 2).testBit i.val then 1 else 0)) =
        (∑ i : Fin s, 2 ^ i.val * binaryExponents s (n / 2) i) * 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [binaryExponents_apply]
      ac_rfl
    rw [htail, ih (n / 2) hdiv]
    omega

variable {R : Type*} [CommSemiring R]

/-- Polynomial pullback along the Frobenius moment curve. -/
noncomputable def momentRestrict (s : ℕ) : MvPolynomial (Fin s) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C fun i => Polynomial.X ^ (2 ^ i.val)

theorem momentRestrict_monomial (s : ℕ) (e : Fin s →₀ ℕ) (a : R) :
    momentRestrict s (MvPolynomial.monomial e a) =
      Polynomial.monomial (∑ i : Fin s, 2 ^ i.val * e i) a := by
  unfold momentRestrict
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.C_mul_X_pow_eq_monomial]

/-- Uniform degree bound for pullback, including non-multilinear inner answers. -/
theorem momentRestrict_natDegree_le {s d : ℕ} (u : MvPolynomial (Fin s) R)
    (hu : u.totalDegree ≤ d) :
    (momentRestrict s u).natDegree ≤ d * 2 ^ (s - 1) := by
  classical
  rw [MvPolynomial.as_sum u, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [momentRestrict_monomial]
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  calc
    (∑ i : Fin s, 2 ^ i.val * e i) ≤ ∑ i : Fin s, 2 ^ (s - 1) * e i :=
      Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega))
    _ = (∑ i : Fin s, e i) * 2 ^ (s - 1) := by
      rw [← Finset.mul_sum, mul_comm]
    _ ≤ d * 2 ^ (s - 1) :=
      Nat.mul_le_mul_right _ <| by
        rw [← Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl)]
        exact (MvPolynomial.le_totalDegree he).trans hu

/-- Lift each of the first (2^s) univariate monomials to a multilinear
monomial in (s) variables. The choice is linear, also after precomposing with a
linear family of line restrictions. -/
noncomputable def binaryLift (s : ℕ) : Polynomial R →ₗ[R] MvPolynomial (Fin s) R :=
  ∑ n ∈ Finset.range (2 ^ s), (Polynomial.lcoeff R n).smulRight
    (MvPolynomial.monomial (binaryExponents s n) 1)

theorem binaryLift_apply (s : ℕ) (p : Polynomial R) :
    binaryLift s p =
      ∑ n ∈ Finset.range (2 ^ s),
        MvPolynomial.monomial (binaryExponents s n) (p.coeff n) := by
  simp [binaryLift, MvPolynomial.smul_monomial]

theorem binaryLift_totalDegree_le (s : ℕ) (p : Polynomial R) :
    (binaryLift s p).totalDegree ≤ s := by
  classical
  rw [binaryLift_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n _
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    (∑ i : Fin s, id (binaryExponents s n i)) ≤ ∑ _i : Fin s, 1 :=
      Finset.sum_le_sum fun i _ => by simp only [binaryExponents_apply, id_eq]; split <;> decide
    _ = s := by simp

theorem momentRestrict_binaryLift (s : ℕ) (p : Polynomial R) (hp : p.natDegree < 2 ^ s) :
    momentRestrict s (binaryLift s p) = p := by
  calc
    momentRestrict s (binaryLift s p) =
        ∑ n ∈ Finset.range (2 ^ s), Polynomial.monomial n (p.coeff n) := by
      rw [binaryLift_apply, map_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [momentRestrict_monomial, sum_binary_digits s n (Finset.mem_range.mp hn)]
    _ = p := (p.as_sum_range' (2 ^ s) hp).symm

theorem eval_momentRestrict (s : ℕ) (u : MvPolynomial (Fin s) R) (t : R) :
    (momentRestrict s u).eval t = MvPolynomial.eval (fun i : Fin s => t ^ (2 ^ i.val)) u := by
  change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C _ u) = _
  rw [MvPolynomial.map_eval₂Hom]
  change MvPolynomial.eval₂Hom
      ((Polynomial.eval₂RingHom (RingHom.id R) t).comp Polynomial.C)
      (fun i : Fin s => Polynomial.evalRingHom t (Polynomial.X ^ (2 ^ i.val))) u = _
  rw [Polynomial.eval₂RingHom_comp_C]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
  rfl

/-- The number of inner coordinates in the paper. -/
def bitLiftWidth (d : ℕ) : ℕ := Nat.clog 2 (d + 1)

/-- The degree of the outer test after pulling an inner answer back. -/
def bitLiftBound (d : ℕ) : ℕ := bitLiftWidth d * 2 ^ (bitLiftWidth d - 1)

theorem degree_lt_bitLiftPower (d : ℕ) : d < 2 ^ bitLiftWidth d :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (d + 1))

theorem degree_le_bitLiftBound (d : ℕ) : d ≤ bitLiftBound d := by
  have hpow := degree_lt_bitLiftPower d
  unfold bitLiftBound
  generalize bitLiftWidth d = s at hpow ⊢
  rcases s with _ | _ | s
  · simp only [pow_zero, zero_mul] at hpow ⊢
    omega
  · change d ≤ 1
    change d < 2 at hpow
    omega
  · change d ≤ (s + 2) * 2 ^ (s + 1)
    change d < 2 ^ (s + 2) at hpow
    calc
      d ≤ 2 ^ (s + 2) := hpow.le
      _ = 2 * 2 ^ (s + 1) := by rw [show s + 2 = (s + 1) + 1 from rfl, pow_succ']
      _ ≤ (s + 2) * 2 ^ (s + 1) := Nat.mul_le_mul_right _ (by omega)

/-- In fixed affine coordinates, the map from an outer polynomial to the
intended bounded-degree inner answer is a linear map. -/
noncomputable def binaryLineLift {F : Type*} [Field F] {m : ℕ} (d : ℕ)
    (a v : Fin m → F) : MvPolynomial (Fin m) F →ₗ[F] MvPolynomial (Fin (bitLiftWidth d)) F :=
  (binaryLift (bitLiftWidth d)).comp
    (MvPolynomial.aeval
      (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)).toLinearMap

/-- Exact completeness ingredient: an outer polynomial of degree at most the
outer input degree is recovered along the moment curve, and the intended
inner answer has the claimed bound on its total degree. -/
theorem binaryLineLift_spec {F : Type*} [Field F] {m d : ℕ}
    (a v : Fin m → F) (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d) :
    (binaryLineLift d a v p).totalDegree ≤ bitLiftWidth d ∧
      momentRestrict (bitLiftWidth d) (binaryLineLift d a v p) = restrictLine p a v := by
  change (binaryLift (bitLiftWidth d) (restrictLine p a v)).totalDegree ≤ bitLiftWidth d ∧
      momentRestrict (bitLiftWidth d) (binaryLift (bitLiftWidth d) (restrictLine p a v)) =
        restrictLine p a v
  exact ⟨binaryLift_totalDegree_le _ _, momentRestrict_binaryLift _ _
    (((natDegree_restrictLine_le p a v).trans hp).trans_lt (degree_lt_bitLiftPower d))⟩

/-- Arbitrary accepted inner polynomials, including powers beyond the
multilinear lifts, produce outer answers of the paper's degree bound. -/
theorem momentRestrict_innerAnswer {d : ℕ} (u : MvPolynomial (Fin (bitLiftWidth d)) R)
    (hu : u.totalDegree ≤ bitLiftWidth d) :
    (momentRestrict (bitLiftWidth d) u).natDegree ≤ bitLiftBound d :=
  momentRestrict_natDegree_le u hu

theorem eval_binaryLineLift {F : Type*} [Field F] {m d : ℕ} (a v : Fin m → F)
    (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d) (t : F) :
    MvPolynomial.eval (fun i : Fin (bitLiftWidth d) => t ^ (2 ^ i.val))
      (binaryLineLift d a v p) = MvPolynomial.eval (fun i => a i + t * v i) p := by
  rw [← eval_momentRestrict, (binaryLineLift_spec a v p hp).2, eval_restrictLine]

end Papers.LowTotalDegree.BCSHalting.CVY
