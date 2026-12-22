module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelExtraction
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelLink
import Mathlib.Tactic

/-! End-to-end quantitative robust proximity after a global polynomial has
been obtained from the ordinary-line branch. The inputs are the padded
matrix and legal answers to the literal curve branches. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset CVY CVY.Weighted HaltingLCSCodeView HaltingLCSKernelCurveCorrection
open HaltingLCSKernelProximity MvPolynomial
open scoped BigOperators

variable {F A B I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype A] [Fintype B] [Nonempty B] [Algebra Bit F] {m n p d : ℕ}

/-- The concrete partial and link curve experiments close the weighted
input estimate, for the actual original input indices. `ell` and
`hRepair` may be provided by the separately proved line-correction theorem. -/
theorem quantitative_core (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F)
    (order : Fin p ≃ PartialSlot A m)
    (nodes : Fin p → F) (hn : Function.Injective nodes) (hroom : p < Fintype.card F)
    (hd : 2 * (d * p) ≤ Fintype.card F - p) (hq : 4 * d ≤ Fintype.card F)
    (ln : Fin 1 → F) (hln : Function.Injective ln) (hlnRoom : 1 < Fintype.card F)
    (hlnDegree : 2 * d ≤ Fintype.card F - 1)
    (coef : MvPolynomial (Fin (m + m)) F) (hcoef : coef.totalDegree ≤ d)
    (Q : MvPolynomial (Fin ((m + m) + 1)) F) (hQ : Q.totalDegree ≤ d)
    (raw : Pt F ((m + m) + 1) → B → Bool) (enc : F → B → Bool)
    (he : ∀ a b, a ≠ b → 2 * hammingDist (enc a) (enc b) = Fintype.card B)
    (candidate : Pt F (m + m) → Pt F ((m + m) + 1) → Polynomial F)
    (hdegree : ∀ z w, (candidate z w).natDegree ≤ d * p)
    (hlegal : ∀ z w,
      (fun s => (candidate z w).eval (nodes (order.symm s))) ∈ partialSpace (eval z coef))
    (linkCand : Fin n → Pt F ((m + m) + 1) → Polynomial F)
    (hlinkDegree : ∀ j w, (linkCand j w).natDegree ≤ d)
    (M : I → Fin n → Bit) (col : Fin n ↪ (Fin m → A)) (row : I → Pt F m)
    (lambda : F →ₗ[Bit] Bit)
    (hdata : ∀ i a, eval (Fin.addCases (row i) (e ∘ col a)) coef = algebraMap Bit F (M i a))
    (hpad : ∀ i b, b ∉ Set.range col → eval (Fin.addCases (row i) (e ∘ b)) coef = 0)
    (bit : Bit → Bool) (hbit : Function.Injective bit)
    (C : Submodule Bit (Word n)) (x : Word n) (μ : PMF (Fin n))
    (hC : ∀ y : Word n, (∀ i, (∑ a, M i a * y a) = 0) → y ∈ C)
    {ell R : ℝ} (hEll : 0 ≤ ell) (hR : 0 ≤ R)
    (hRepair : (𝔼 z : Pt F ((m + m) + 1), relDist (raw z) (enc (eval z Q))) ≤
      (1 + 2 * R) * ell) :
    let rawPartial := 𝔼 z : Pt F (m + m), 𝔼 w : Pt F ((m + m) + 1),
      relDist (read nodes (indexedPartial e gammaX gamma order z) w raw)
        (proofWord nodes enc (candidate z w))
    let rawLink := bitRealExpect μ (fun j => 𝔼 w : Pt F ((m + m) + 1),
      relDist (readLink ln (fun _ => tagged gammaX 0 (e ∘ col j)) w raw (bit (x j)))
        (proofLink ln enc (bit ∘ lambda) (ln 0) (linkCand j w)))
    inputDistance C μ x ≤ (48 * (1 + R)) * ((ell + rawPartial + rawLink) / 3) := by
  classical
  dsimp only
  let y (j : Fin n) := lambda (inputSlice gammaX Q (e ∘ col j))
  let rawPartial := 𝔼 z : Pt F (m + m), 𝔼 w : Pt F ((m + m) + 1),
    relDist (read nodes (indexedPartial e gammaX gamma order z) w raw)
      (proofWord nodes enc (candidate z w))
  let rawLink := bitRealExpect μ (fun j => 𝔼 w : Pt F ((m + m) + 1),
    relDist (readLink ln (fun _ => tagged gammaX 0 (e ∘ col j)) w raw (bit (x j)))
      (proofLink ln enc (bit ∘ lambda) (ln 0) (linkCand j w)))
  let repair := 𝔼 z : Pt F ((m + m) + 1), relDist (raw z) (enc (eval z Q))
  have hnon {T : Type} [Fintype T] (a b : T → Bool) : 0 ≤ relDist a b := by
    unfold relDist
    positivity
  have hr₀ : 0 ≤ repair := expect_nonneg fun _ _ => hnon _ _
  have hp₀ : 0 ≤ rawPartial := expect_nonneg fun _ _ => expect_nonneg fun _ _ => hnon _ _
  have hl₀ : 0 ≤ rawLink := realExpect_nonneg _ fun _ => expect_nonneg fun _ _ => hnon _ _
  have hp : y ∉ C → 1 / 8 ≤ rawPartial + repair := by
    intro hy
    have hz : ∃ r, checkedResidual e gammaX gamma coef Q r ≠ 0 := by
      by_contra! hc
      exact hy (hC y (original_kernel_from_zero_residuals e gammaX gamma coef Q hc
        M col row lambda hdata hpad))
    obtain ⟨r, hr⟩ := hz
    exact nonzero_residual_cost e gammaX gamma order nodes hn hroom hd hq coef hcoef
      Q hQ raw enc he candidate hdegree hlegal r hr
  have hl := weighted_link_cost ln hln hlnRoom (by simpa using hlnDegree)
    (fun j _ => tagged gammaX 0 (e ∘ col j)) 0 (bit ∘ x) μ (bit ∘ lambda)
    enc he Q hQ raw linkCand (by simpa using hlinkDegree)
  have hdist : distPMF μ x y ≤ 8 * (rawLink + repair / 2) := by
    rw [distPMF]
    calc
      _ = 8 * bitRealExpect μ (fun j => if (bit ∘ x) j ≠
          (bit ∘ lambda) (eval (tagged gammaX 0 (e ∘ col j)) Q) then (1 / 8 : ℝ) else 0) := by
        rw [← realExpect_const_mul]
        congr 1
        funext j
        by_cases h : x j = y j
        · simp [mismatch, h, Function.comp_apply, show bit (lambda
            (eval (tagged gammaX 0 (e ∘ col j)) Q)) = bit (y j) from rfl]
        · have h' : bit (x j) ≠ bit (y j) := fun he => h (hbit he)
          simp [mismatch, h, Function.comp_apply, show bit (lambda
            (eval (tagged gammaX 0 (e ∘ col j)) Q)) = bit (y j) from rfl, h']
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by norm_num)
  exact proximity_from_three_branches C μ x y hEll hp₀ hl₀ hR hRepair
    (le_refl (rawPartial + repair)) (by linarith only [hr₀] :
      rawLink + repair / 2 ≤ rawLink + repair) hp hdist

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
