module

public import Papers.LowTotalDegree.BCSHalting.CVYBitSampler
public import Papers.LowTotalDegree.BCSHalting.CVYBitInterpolation
public import Papers.LowTotalDegree.BCSHalting.CVYBitParameters
import Mathlib.Tactic

/-! Exact perfect answers for the CVY bit game, including all tests of the
sampler and their prime-field linearity. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

variable {F : Type} [Field F] {k m d s : ℕ}

noncomputable def lineCoefficientMap (s : ℕ) {m : ℕ} (x v : Point F m) :
    MvPolynomial (Fin m) F →ₗ[F] Coefficients F s :=
  (coefficientVector s).comp (MvPolynomial.aeval
    (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X)).toLinearMap

theorem lineCoefficientMap_eval {m : ℕ} {p : MvPolynomial (Fin m) F}
    (hp : p.totalDegree ≤ s) (x v : Point F m) (t : F) :
    coefficientEval s t (lineCoefficientMap s x v p) =
      MvPolynomial.eval (x + t • v) p := by
  change coefficientEval s t (coefficientVector s (restrictLine p x v)) = _
  rw [coefficientEval_coefficientVector _ ((natDegree_restrictLine_le p x v).trans hp)]
  exact eval_restrictLine p x v t

variable [Fintype F] [DecidableEq F]

noncomputable def honestInner (locations : Fin k → Point F m) (j : OuterQuestion F k m) :
    MvPolynomial (Fin m) F →ₗ[F] MvPolynomial (Fin (bitLiftWidth d)) F :=
  binaryLineLift d (outerBase locations j) (outerStep j)

noncomputable def honestAlice (locations : Fin k → Point F m) :
    AliceQuestion F k m (bitLiftWidth d) →
      MvPolynomial (Fin m) F →ₗ[F] Coefficients F (bitLiftWidth d)
  | .inl (j, l) =>
    (lineCoefficientMap (bitLiftWidth d) (LocalVerifierSampler.base l)
      (LocalVerifierSampler.direction l)).comp (honestInner locations j)
  | .inr (j, t, z) =>
    (lineCoefficientMap (bitLiftWidth d) (momentPoint (bitLiftWidth d) t) z).comp
      (honestInner locations j)

noncomputable def honestBobField (locations : Fin k → Point F m) :
    BobFieldQuestion F k m (bitLiftWidth d) → MvPolynomial (Fin m) F →ₗ[F] F
  | .inl (j, y) => (MvPolynomial.aeval y).toLinearMap.comp (honestInner locations j)
  | .inr x => (MvPolynomial.aeval x).toLinearMap

theorem honestInner_degree (locations : Fin k → Point F m) (j : OuterQuestion F k m)
    (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d) :
    (honestInner (d := d) locations j p).totalDegree ≤ bitLiftWidth d :=
  (binaryLineLift_spec (outerBase locations j) (outerStep j) p hp).1

theorem honestOrdinary_eval (locations : Fin k → Point F m) (j : OuterQuestion F k m)
    (l : LocalVerifierSampler.Line F (bitLiftWidth d)) (u : F)
    (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d) :
    coefficientEval (bitLiftWidth d) u (honestAlice locations (.inl (j, l)) p) =
      honestBobField locations (.inl (j, LocalVerifierSampler.point l u)) p :=
  lineCoefficientMap_eval (honestInner_degree locations j p hp)
    (LocalVerifierSampler.base l) (LocalVerifierSampler.direction l) u

theorem honestProbe_eval (locations : Fin k → Point F m) (j : OuterQuestion F k m)
    (t : F) (z : Point F (bitLiftWidth d)) (u : F)
    (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d) :
    coefficientEval (bitLiftWidth d) u (honestAlice locations (.inr (j, t, z)) p) =
      honestBobField locations (.inl (j, probePoint t z u)) p :=
  lineCoefficientMap_eval (honestInner_degree locations j p hp) (momentPoint _ t) z u

theorem honestProbe_zero (locations : Fin k → Point F m) (j : OuterQuestion F k m)
    (t : F) (z : Point F (bitLiftWidth d))
    (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d) :
    coefficientEval (bitLiftWidth d) 0 (honestAlice locations (.inr (j, t, z)) p) =
      honestBobField (d := d) locations (.inr (outerPoint locations j t)) p := by
  rw [honestProbe_eval locations j t z 0 p hp]
  change MvPolynomial.eval (momentPoint (bitLiftWidth d) t + 0 • z)
      (binaryLineLift d (outerBase locations j) (outerStep j) p) =
    MvPolynomial.eval (outerPoint locations j t) p
  rw [zero_smul, add_zero]
  exact eval_binaryLineLift (outerBase locations j) (outerStep j) p hp t

/-- Pointwise completeness on every private draw; this is stronger than
requiring success just on draws of nonzero probability. -/
theorem honest_accepts_draw (locations : Fin k → Point F m) (p : MvPolynomial (Fin m) F)
    (hp : p.totalDegree ≤ d) (lambda : F → Bit) (bits : Fin k → Bit)
    (hpoint : ∀ i, lambda (MvPolynomial.eval (locations i) p) = bits i)
    (draw : BitDraw F k m (bitLiftWidth d)) :
    bitAccepts lambda (fun a => honestAlice locations a p) (fun b => honestBobField locations b p)
      bits (testForDraw locations draw) := by
  rcases draw with ⟨j, l, u⟩ | ⟨⟨j, t, z⟩, opt⟩
  · exact honestOrdinary_eval locations j l u p hp
  · cases opt with
    | some u => exact honestProbe_eval locations j t z u.val p hp
    | none =>
      rcases j with l | ⟨i, v⟩
      · exact honestProbe_zero locations (.inl l) t z p hp
      · by_cases ht : t = 0
        · subst t
          simp only [testForDraw, ite_true, bitAccepts]
          rw [honestProbe_zero locations (.inr (i, v)) 0 z p hp]
          simpa [honestBobField, outerPoint, outerBase] using hpoint i
        · simpa only [testForDraw, ite_eq_right ht, bitAccepts] using
            honestProbe_zero locations (.inr (i, v)) t z p hp

variable [Algebra Bit F] {h : ℕ}

noncomputable def scalarRead (s : ℕ) (t : F) : Coefficients F s →ₗ[Bit] F :=
  (coefficientEval s t).restrictScalars Bit

noncomputable def bitRead (s : ℕ) (lambda : F →ₗ[Bit] Bit) : Coefficients F s →ₗ[Bit] Bit :=
  lambda.comp (scalarRead s 0)

omit [Fintype F] [DecidableEq F] in
theorem lambda_fieldBit (lambda : F →ₗ[Bit] Bit) (hfun : lambda 1 = 1) (b : Bit) :
    lambda (algebraMap Bit F b) = b := by
  have he : algebraMap Bit F b = b • (1 : F) := by rw [Algebra.smul_def, mul_one]
  rw [he, map_smul, hfun, smul_eq_mul, mul_one]

def gridDegree (h m : ℕ) : ℕ := m * (h - 1)

/-- Linear answers on Alice's questions as functions of the designated bits. -/
noncomputable def gridHonestAlice (nodes : Fin h → F) (labels : Fin k → Fin m → Fin h)
    (a : AliceQuestion F k m (bitLiftWidth (gridDegree h m))) :
    (Fin k → Bit) →ₗ[Bit] Coefficients F (bitLiftWidth (gridDegree h m)) :=
  ((honestAlice (gridPoint nodes ∘ labels) a).restrictScalars Bit).comp
    (bitGridInterpolation nodes labels)

/-- Linear answers on Bob's scalar questions; his bit answers are the
linear coordinate maps (LinearMap.proj i). -/
noncomputable def gridHonestBob (nodes : Fin h → F) (labels : Fin k → Fin m → Fin h)
    (b : BobFieldQuestion F k m (bitLiftWidth (gridDegree h m))) :
    (Fin k → Bit) →ₗ[Bit] F :=
  ((honestBobField (gridPoint nodes ∘ labels) b).restrictScalars Bit).comp
    (bitGridInterpolation nodes labels)

theorem gridHonest_accepts_draw {nodes : Fin h → F} (hn : Function.Injective nodes)
    {labels : Fin k → Fin m → Fin h} (hl : Function.Injective labels)
    (lambda : F →ₗ[Bit] Bit) (hfun : lambda 1 = 1) (bits : Fin k → Bit)
    (draw : BitDraw F k m (bitLiftWidth (gridDegree h m))) :
    bitAccepts lambda (fun a => gridHonestAlice nodes labels a bits)
      (fun b => gridHonestBob nodes labels b bits) bits
      (testForDraw (gridPoint nodes ∘ labels) draw) := by
  exact honest_accepts_draw (gridPoint nodes ∘ labels) (bitGridInterpolation nodes labels bits)
    (bitGridInterpolation_degree nodes labels bits) lambda bits
    (fun i => (congrArg lambda (eval_bitGridInterpolation_at hn hl bits i)).trans
      (lambda_fieldBit lambda hfun (bits i))) draw

/-- Every test in the support of the exact game is won by the linear honest
answers, with Bob returning the prescribed bit at each designated question. -/
theorem gridHonest_perfect {nodes : Fin h → F} (hn : Function.Injective nodes)
    {labels : Fin k → Fin m → Fin h} (hl : Function.Injective labels)
    (lambda : F →ₗ[Bit] Bit) (hfun : lambda 1 = 1)
    (hk : 0 < k) (hm : 0 < m) (hs : 0 < bitLiftWidth (gridDegree h m))
    (bits : Fin k → Bit) {test : BitTest F k m (bitLiftWidth (gridDegree h m))}
    (ht : test ∈ (bitTestLaw (gridPoint nodes ∘ labels) hk hm hs).support) :
    bitAccepts lambda (fun a => gridHonestAlice nodes labels a bits)
      (fun b => gridHonestBob nodes labels b bits) bits test := by
  obtain ⟨draw, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  exact gridHonest_accepts_draw hn hl lambda hfun bits draw

section Concrete

variable (C k : ℕ) [Fintype (BitField C k)] [DecidableEq (BitField C k)]

/-- The concrete game with the paper's parameters, exact half-branch law,
grid embedding, and finite characteristic-two field. -/
noncomputable def concreteBitTestLaw (hk : 0 < k) :
    PMF (BitTest (BitField C k) k (bitOuterDim k) (bitInnerDim k)) :=
  bitTestLaw (gridPoint (concreteGridNodes C k) ∘ concreteGridLabels k)
    hk (bitOuterDim_pos k) (bitInnerDim_pos k)

noncomputable def concreteBitAlice
    (a : AliceQuestion (BitField C k) k (bitOuterDim k) (bitInnerDim k)) :
    (Fin k → Bit) →ₗ[Bit] Coefficients (BitField C k) (bitInnerDim k) :=
  gridHonestAlice (concreteGridNodes C k) (concreteGridLabels k) a

noncomputable def concreteBitBob
    (b : BobFieldQuestion (BitField C k) k (bitOuterDim k) (bitInnerDim k)) :
    (Fin k → Bit) →ₗ[Bit] BitField C k :=
  gridHonestBob (concreteGridNodes C k) (concreteGridLabels k) b

theorem concreteBit_perfect (hk : 0 < k) (bits : Fin k → Bit)
    (test : BitTest (BitField C k) k (bitOuterDim k) (bitInnerDim k))
    (ht : test ∈ (concreteBitTestLaw C k hk).support) :
    bitAccepts (concreteBitFunctional C k) (fun a => concreteBitAlice C k a bits)
      (fun b => concreteBitBob C k b bits) bits test :=
  gridHonest_perfect (concreteGridNodes C k).injective (concreteGridLabels k).injective
    (concreteBitFunctional C k) (concreteBitFunctional_one C k) hk (bitOuterDim_pos k)
    (bitInnerDim_pos k) bits ht

open scoped Classical in
theorem concreteBit_successMass (hk : 0 < k) (bits : Fin k → Bit) :
    (∑' test, if bitAccepts (concreteBitFunctional C k) (fun a => concreteBitAlice C k a bits)
      (fun b => concreteBitBob C k b bits) bits test
      then concreteBitTestLaw C k hk test else 0) = 1 := by
  calc
    _ = ∑' test, concreteBitTestLaw C k hk test := by
      apply tsum_congr
      intro test
      by_cases htest : concreteBitTestLaw C k hk test = 0
      · simp [htest]
      · exact ite_eq_left (concreteBit_perfect C k hk bits test
          ((PMF.mem_support_iff _ _).mpr htest))
    _ = 1 := (concreteBitTestLaw C k hk).tsum_coe

end Concrete

end Papers.LowTotalDegree.BCSHalting.CVY
