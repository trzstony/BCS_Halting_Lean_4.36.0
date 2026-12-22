module

public import MIPRE.Foundations.GameTransport
public import Papers.LowTotalDegree.BCSHalting.BaseSchmidtPreparation
import Mathlib.Tactic

/-! The pinned Vidick pure/projective game model has exactly the same
unrestricted value as the manuscript's mixed-state/POVM model. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.VidickGameValueBridge

open QuantumParallelRepetition Matrix WithLp
open scoped BigOperators Kronecker InnerProductSpace ComplexOrder MatrixOrder

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def convert (G : Game X Y A B) : MIPRE.Game X Y A B :=
  ⟨G.questionWeight, G.weight_nonneg, G.weight_normalized, G.predicate⟩

def ofProjectors {Q C d : Type} [Fintype C] [Fintype d] [DecidableEq d]
    (P : MIPRE.ProjectiveMeasurement Q C (Matrix d d ℂ)) (q : Q) : POVM C d :=
  ⟨P.M q, fun a => by
    have h := Matrix.posSemidef_conjTranspose_mul_self (P.M q a)
    rw [← star_eq_conjTranspose, P.selfAdjoint, P.projective] at h
    exact h, P.normalized q⟩

def toProjectors {Q C d : Type} [Fintype C] [Fintype d] [DecidableEq d]
    (P : Q → POVM C d) (hP : ∀ q a, (P q).effect a * (P q).effect a = (P q).effect a) :
    MIPRE.ProjectiveMeasurement Q C (Matrix d d ℂ) :=
  ⟨fun q => (P q).effect, fun q a => ((P q).positive a).isHermitian.eq,
    hP, fun q => (P q).complete⟩

theorem dot_unit {d : Type} [Fintype d] (z : EuclideanSpace ℂ d) (hz : ‖z‖ = 1) :
    star (ofLp z) ⬝ᵥ ofLp z = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hz]
  norm_num

theorem norm_unit {d : Type} [Fintype d] (z : d → ℂ) (hz : star z ⬝ᵥ z = 1) :
    ‖(toLp 2 z : EuclideanSpace ℂ d)‖ = 1 := by
  let u : EuclideanSpace ℂ d := toLp 2 z
  have hInner : ⟪u, u⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact hz
  have hr := inner_self_eq_norm_sq (𝕜 := ℂ) u
  change Complex.re ⟪u, u⟫_ℂ = ‖u‖ ^ 2 at hr
  rw [hInner] at hr
  norm_num at hr
  change ‖u‖ = 1
  nlinarith [norm_nonneg u]

def pureToVidick (G : Game X Y A B) {m n : ℕ}
    (z : EuclideanSpace ℂ (Fin m × Fin n)) (hz : ‖z‖ = 1)
    (P : X → POVM A (Fin m)) (Q : Y → POVM B (Fin n))
    (hP : ∀ x a, (P x).effect a * (P x).effect a = (P x).effect a)
    (hQ : ∀ y b, (Q y).effect b * (Q y).effect b = (Q y).effect b) :
    MIPRE.TensorProductStrategy (convert G) :=
  ⟨m, n, ofLp z, dot_unit z hz, toProjectors P hP, toProjectors Q hQ⟩

theorem pureToVidick_value (G : Game X Y A B) {m n : ℕ}
    (z : EuclideanSpace ℂ (Fin m × Fin n)) (hz : ‖z‖ = 1)
    (P : X → POVM A (Fin m)) (Q : Y → POVM B (Fin n))
    (hP : ∀ x a, (P x).effect a * (P x).effect a = (P x).effect a)
    (hQ : ∀ y b, (Q y).effect b * (Q y).effect b = (Q y).effect b) :
    (pureToVidick G z hz P Q hP hQ).value = (pureVectorStrategy G z hz P Q).winProbability := by
  unfold MIPRE.TensorProductStrategy.value Strategy.winProbability
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [pureVectorStrategy_outcomeProbability, quadraticExpectation,
    EuclideanSpace.inner_eq_star_dotProduct]
  cases h : G.predicate x y a b <;> simp [convert, pureToVidick, toProjectors, h]
  exact Or.inl (congrArg Complex.re (dotProduct_comm _ _))

theorem exists_vidick_strategy (G : Game X Y A B) [Nonempty A] [Nonempty B] (S : Strategy G) :
    ∃ T : MIPRE.TensorProductStrategy (convert G), T.value = S.winProbability := by
  classical
  let a₀ : A := Classical.choice inferInstance
  let b₀ : B := Classical.choice inferInstance
  obtain ⟨D, hD, hDS⟩ := GameDilation.exists_projective_strategy S a₀ b₀
  have hPure := BaseSchmidtPreparation.strategy_diagonal_form D hD (fun _ _ => True)
    (fun _ => a₀) (fun _ => b₀) (fun _ => trivial) (fun _ _ h => (h trivial).elim)
  obtain ⟨m, lam, hn, P, Q, _, hPQ, _, hPD⟩ := hPure
  let z := diagonalSchmidtState lam
  have hp (x : X) (a : A) : (P x).effect a * (P x).effect a = (P x).effect a := hPQ.1 x a
  have hq (y : Y) (b : B) : (Q y).effect b * (Q y).effect b = (Q y).effect b := hPQ.2 y b
  refine ⟨pureToVidick G z hn P Q hp hq, (pureToVidick_value G z hn P Q hp hq).trans ?_⟩
  change (pureVectorStrategy G (diagonalSchmidtState lam) hn P Q).winProbability = S.winProbability
  unfold Strategy.winProbability
  simp only [hPD, hDS]

theorem exists_mixed_strategy (G : Game X Y A B) (T : MIPRE.TensorProductStrategy (convert G)) :
    ∃ S : Strategy G, S.winProbability = T.value := by
  let z : EuclideanSpace ℂ (Fin T.dA × Fin T.dB) := toLp 2 T.ψ
  let hz : ‖z‖ = 1 := norm_unit T.ψ T.ψ_unit
  let P := ofProjectors T.PA
  let Q := ofProjectors T.PB
  have hP (x : X) (a : A) : (P x).effect a * (P x).effect a = (P x).effect a := T.PA.projective x a
  have hQ (y : Y) (b : B) : (Q y).effect b * (Q y).effect b = (Q y).effect b := T.PB.projective y b
  refine ⟨pureVectorStrategy G z hz P Q, ?_⟩
  rw [← pureToVidick_value G z hz P Q hP hQ]
  rfl

theorem value_eq (G : Game X Y A B) [Nonempty A] [Nonempty B] :
    MIPRE.quantumValue (convert G) = entangledValue G := by
  rw [MIPRE.quantumValue, ← sSup_range]
  unfold entangledValue
  congr 1
  ext r
  constructor
  · rintro ⟨T, rfl⟩
    exact exists_mixed_strategy G T
  · rintro ⟨S, rfl⟩
    exact exists_vidick_strategy G S

end Papers.LowTotalDegree.BCSHalting.VidickGameValueBridge
