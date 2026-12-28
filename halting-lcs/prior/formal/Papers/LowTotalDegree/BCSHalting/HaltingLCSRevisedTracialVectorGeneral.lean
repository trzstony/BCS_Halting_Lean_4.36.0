module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSTraceVector
public import Papers.LowTotalDegree.BCSHalting.SharpBlock
public import Papers.LowTotalDegree.Stability
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! The standalone predictable-vector lemma of Halting-LCS §2 in the full
weak field-size range. The proof uses the verified arbitrary-table predictor
and a positive-semidefinite score argument, without a global classical decoder. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialVectorGeneral

open Matrix Finset Cslib.Quantum StrategyMatrix FilterIteration
open CVYBase (maxDensity maxDensity_psd maxDensity_trace maxDensity_pairTrace)
open CVYBase (normTrace normTrace_apply normTrace_one)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

open HaltingLCSTraceVector
section Conditional

variable {F D V : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype V] {m d : ℕ}

local notation "X" => (Fin m → F)
local notation "W" => (X → F)
local notation "M" => Matrix D D ℂ
local notation "ρ" => (maxDensity D)
local notation "μ" => (EndToEnd.lineLaw (F := F) (m := m))
local notation "C" => (EndToEnd.code F m d)
local notation "nX" => (Fintype.card X : ℝ)

local notation "H" => EuclideanSpace ℂ D

omit [Field F] in
theorem extract_in_povm (L : X → POVM F D) (Q : POVM W D)
    (β : ℝ)
    (hscore : 1 - β < ∑ f, normTrace (scoreOp L f * Q.effect f)) :
    ∃ f : W, ∃ u : H, ‖u‖ = 1 ∧
      1 - HaltingLCSTraceVector.qform (scoreOp L f) u < β := by
  classical
  let R (f : W) : M := (1 - β) • (1 : M) - scoreOp L f
  have htrace : (∑ f, normTrace (R f * Q.effect f)) < 0 := by
    have he : (∑ f, normTrace (R f * Q.effect f)) =
        (1 - β) - ∑ f, normTrace (scoreOp L f * Q.effect f) := by
      simp only [R, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, map_sub, map_smul,
        smul_eq_mul, sum_sub_distrib, ← Finset.mul_sum, ← map_sum, Q.sum_effect,
        normTrace_one, mul_one]
    rw [he]
    exact sub_neg.mpr hscore
  obtain ⟨f, hf⟩ : ∃ f : W, normTrace (R f * Q.effect f) < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (sum_nonneg fun f _ => hn f)) htrace
  let T := CFC.sqrt (Q.effect f)
  have hT : T * T = Q.effect f := CFC.sqrt_mul_sqrt_self _ (Q.posSemidef f).nonneg
  have hTH : Tᴴ = T := (CFC.sqrt_nonneg (Q.effect f)).posSemidef.isHermitian.eq
  have hR : (R f).IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 - β : ℝ))).sub (scoreOp_isHermitian L f)
  have hB : (Tᴴ * R f * T).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ hR
  have hBtrace : normTrace (Tᴴ * R f * T) < 0 := by
    rw [normTrace_apply] at hf ⊢
    rw [hTH, Matrix.mul_assoc, Matrix.trace_mul_comm T, Matrix.mul_assoc, hT]
    exact hf
  obtain ⟨z, hz⟩ : ∃ z : D → ℂ, (star z ⬝ᵥ ((Tᴴ * R f * T) *ᵥ z)).re < 0 := by
    by_contra! hn
    have hp := ChoiMap.psd_of_re_nonneg hB hn
    have hp' : 0 ≤ normTrace (Tᴴ * R f * T) := by
      rw [normTrace_apply]
      exact div_nonneg (Complex.nonneg_iff.mp hp.trace_nonneg).1 (by positivity)
    exact (not_lt_of_ge hp') hBtrace
  let v : H := WithLp.toLp 2 (T *ᵥ z)
  have hv : HaltingLCSTraceVector.qform (R f) v < 0 := by
    change (star (T *ᵥ z) ⬝ᵥ (R f *ᵥ (T *ᵥ z))).re < 0
    simpa only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.vecMul_vecMul] using hz
  have hv₀ : v ≠ 0 := by
    intro he
    simp [he, HaltingLCSTraceVector.qform] at hv
  let u : H := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv₀
  refine ⟨f, u, hu, ?_⟩
  have huneg : HaltingLCSTraceVector.qform (R f) u < 0 := by
    change HaltingLCSTraceVector.qform (R f) (‖v‖⁻¹ • v) < 0
    rw [qform_scale_vector]
    exact mul_neg_of_pos_of_neg (by positivity : 0 < (‖v‖⁻¹ : ℝ) ^ 2) hv
  simp only [R, qform_sub, qform_scale_matrix, qform_one, hu, one_pow, mul_one] at huneg
  linarith only [huneg]


/-- The threshold depends only on the requested error, not dimension or q. -/
def threshold (β : ℝ) : ℝ := β / (2 : ℝ)^122

theorem threshold_pos {β : ℝ} (hβ : 0 < β) : 0 < threshold β := by
  unfold threshold
  positivity

/-- Exact standalone form of the predictable-vector lemma. The predicted
word is an arbitrary table; no total-degree classical decoding assumption
is needed to obtain it. -/
theorem predictable_table (hm : 1 ≤ m)
    (hq : 2*d+1 ≤ Fintype.card F)
    (A : Finset X → POVM W D)
    (hLegal : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g → (A S).effect g = 0)
    {β : ℝ} (he : pointDefect hm A < threshold β) :
    ∃ f : W, ∃ u : H, ‖u‖ = 1 ∧
      1 - ∑ x, HaltingLCSTraceVector.qform ((conditionalPoint hm A x).effect (f x)) u / nX < β := by
  classical
  have hlegal' : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g →
      (transposePOVM (A S)).effect g = 0 := by
    intro S hS g hg
    change ((A S).effect g)ᵀ = 0
    rw [hLegal S hS g hg, transpose_zero]
  obtain ⟨w₀,hw₀⟩ := EndToEnd.code_nonempty (F := F) (m := m) d
  have hdefault (S : Finset X) (_ : μ S ≠ 0) : EndToEnd.Legal C S w₀ :=
    ⟨w₀,hw₀,fun _ _ => rfl⟩
  have hcollision (S : Finset X) (hS : μ S ≠ 0) (g k : W)
      (hg : EndToEnd.Legal C S g) (hk : EndToEnd.Legal C S k)
      (hne : ∃ z ∈ S, g z ≠ k z) :
      ((S.filter fun x => g x = k x).card : ℝ) ≤ ((S.card : ℝ)-1)/2 := by
    have hSl : S ∈ (EndToEnd.lines : Finset (Finset X)) := by
      by_contra h'; simp [EndToEnd.lineLaw, h'] at hS
    obtain ⟨a,v,hv,rfl⟩ := EndToEnd.mem_lines.mp hSl
    have h := EndToEnd.line_agree_le hv hg hk hne
    rw [EndToEnd.card_line hv]
    have ha : (((EndToEnd.line a v).filter fun x => g x = k x).card : ℝ) ≤ d := by exact_mod_cast h
    have hq' : (2*d+1 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
    linarith
  obtain ⟨Q,hQ⟩ := sharp_density_table_legal maxDensity_psd maxDensity_trace
    (EndToEnd.lineLaw_isPairLaw hm) w₀ hdefault hcollision
    (fun S => transposePOVM (A S)) (conditionalPoint hm A) hlegal'
  rw [conditional_loss_eq] at hQ
  rw [incidence_loss_eq hm A (fun _ => Q) (fun x w => w x), ← score_average] at hQ
  have he' : (2 : ℝ)^122 * pointDefect hm A < β := by
    unfold threshold at he
    simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^122)).mp he
  have hs : 1-β < ∑ f, normTrace (scoreOp (conditionalPoint hm A) f * Q.effect f) := by
    linarith only [hQ.trans_lt he']
  obtain ⟨f,u,hu,h⟩ := extract_in_povm (conditionalPoint hm A) Q β hs
  exact ⟨f,u,hu,by rwa [qform_scoreOp] at h⟩

theorem predictable_vector (hm : 1 ≤ m) (hq : 2*d+1 ≤ Fintype.card F)
    (A : Finset X → POVM W D)
    (hLegal : ∀ S, μ S ≠ 0 → ∀ g, ¬EndToEnd.Legal C S g → (A S).effect g = 0)
    {β : ℝ} (he : pointDefect hm A < threshold β) :
    ∃ u : H, ‖u‖ = 1 ∧
      1 - ∑ x, maxProb (conditionalPoint hm A x) u / nX < β := by
  obtain ⟨f,u,hu,h⟩ := predictable_table hm hq A hLegal he
  refine ⟨u,hu,lt_of_le_of_lt ?_ h⟩
  apply sub_le_sub_left
  exact sum_le_sum fun x _ => div_le_div_of_nonneg_right
    (le_maxProb _ _ _) (by positivity)

theorem predictable_vector_parameterized {U : Type} [Fintype U] (hm : 0 < m)
    (hq : 2*d+1 ≤ Fintype.card F)
    (A : LocalVerifierSampler.Line F m → POVM U D)
    (p : LocalVerifierSampler.Line F m → U → Polynomial F)
    (hp : ∀ l u, (p l u).natDegree ≤ d) {β : ℝ}
    (he : quadraticDefect hm (CVY.bitLinePOVM hm A p) 1 < threshold β) :
    ∃ u : H, ‖u‖ = 1 ∧
      1 - ∑ x, maxProb (conditionalPoint hm (CVY.bitLinePOVM hm A p) x) u / nX < β := by
  rw [quadraticDefect_one] at he
  exact predictable_vector hm hq (CVY.bitLinePOVM hm A p) (CVY.bitLinePOVM_legal hm A p hp) he

end Conditional
end Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialVectorGeneral

#print axioms Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialVectorGeneral.predictable_table
#print axioms Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialVectorGeneral.predictable_vector_parameterized
