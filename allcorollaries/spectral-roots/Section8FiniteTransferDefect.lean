import Section8Correction
import Papers.LowTotalDegree.BCSHalting.TracialRoundedSignAction
import Mathlib.Topology.Order.Lattice

/-! Varying test lists at the selected corner. An arbitrary section
of finite tests is interpreted by an exact root in the limit, and
each exact root test has such a section. A coordinate maximizing
section proves convergence of the entire maximum. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8FiniteTransferDefect

open Papers.LowTotalDegree.BCSHalting
open Filter Topology Matrix CenterSignRounding
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterHamming
open TracialFiniteSignLimit TracialRoundedSignAction TracialInvariantSignCorrection
open RootSystem Section8Correction

variable {I A G : Type} [Ring A] [Algebra (ZMod 2) A] [Group G] [RootSystem I A G]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
variable (Z : ∀ n, Atoms (J n) (Fin (dim n)))
variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)

local notation "U[" n "]" => unitary (Matrix (Fin (dim n)) (Fin (dim n)) ℂ)
local notation "S" => Signs dim Ω Z
local notation "d" => hamming dim Ω Z
local notation "C" => conjugateSign dim Ω Z φ hPres

def exactTests (i : I) (E : Submodule (ZMod 2) A) : Set G :=
  {g | ∃ (j k : I) (hjk : j ≠ k) (_ : k ≠ i) (s : A) (_ : s ∈ E),
    g = root j k hjk s}

structure VaryingTests (i : I) (E : Submodule (ZMod 2) A) (T : ℕ → Type) where
  unitAt : ∀ n, T n → U[n]
  rootOf : (∀ n, T n) → G
  lift : ∀ t, TracialUnitaryQuotient.q Ω dim (fun n => unitAt n (t n)) = φ (rootOf t)
  valid : ∀ t, rootOf t ∈ exactTests i E
  covers : ∀ g ∈ exactTests i E, ∃ t, rootOf t = g

variable {dim Ω φ} {i : I} {E : Submodule (ZMod 2) A} {T : ℕ → Type}
variable [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
variable (R : VaryingTests dim Ω φ i E T)

def finiteEta (n : ℕ) (x : J n → ZMod 2) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := T n)) fun t =>
    finiteDist dim Z n (roundAction dim Z n (R.unitAt n t) x) x

theorem finiteEta_zero (n : ℕ) : finiteEta Z R n 0 = 0 := by
  unfold finiteEta
  simp only [roundAction_zero, finiteDist_self]
  exact Finset.sup'_const (Finset.univ_nonempty (α := T n)) _

theorem finiteEta_nonneg (n : ℕ) (x : J n → ZMod 2) : 0 ≤ finiteEta Z R n x := by
  let t : T n := Classical.choice inferInstance
  unfold finiteEta
  exact (finiteDist_nonneg dim Z n (roundAction dim Z n (R.unitAt n t) x) x).trans
    (Finset.le_sup' (fun s => finiteDist dim Z n (roundAction dim Z n (R.unitAt n s) x) x)
      (Finset.mem_univ t))

omit [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] in
theorem test_limit (x : ∀ n, J n → ZMod 2) (t : ∀ n, T n) :
    Tendsto (fun n => finiteDist dim Z n (roundAction dim Z n (R.unitAt n (t n)) (x n)) (x n))
      Ω (𝓝 (d (C (R.rootOf t) (point dim Ω Z x)) (point dim Ω Z x))) := by
  have h := finiteDist_limit dim Ω Z (fun n => roundAction dim Z n (R.unitAt n (t n)) (x n)) x
  rwa [point_roundAction dim Ω Z φ hPres _ _ (R.lift t)] at h

set_option maxHeartbeats 1200000 in
theorem finiteEta_limit (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n)
    (x : ∀ n, J n → ZMod 2) :
    Tendsto (fun n => finiteEta Z R n (x n)) Ω
      (𝓝 (eta dim Ω Z φ hPres i E (point dim Ω Z x))) := by
  obtain ⟨s, hs⟩ : ∃ s : ∀ n, T n, ∀ n, finiteEta Z R n (x n) =
      finiteDist dim Z n (roundAction dim Z n (R.unitAt n (s n)) (x n)) (x n) := by
    have h (n : ℕ) : ∃ t : T n, finiteEta Z R n (x n) =
        finiteDist dim Z n (roundAction dim Z n (R.unitAt n t) (x n)) (x n) := by
      obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := T n))
        (fun t => finiteDist dim Z n (roundAction dim Z n (R.unitAt n t) (x n)) (x n))
      exact ⟨t,ht⟩
    choose s hs using h
    exact ⟨s,hs⟩
  let y := point dim Ω Z x
  let m := d (C (R.rootOf s) y) y
  have hm : Tendsto (fun n => finiteEta Z R n (x n)) Ω (𝓝 m) := by
    simpa only [hs] using test_limit Z hPres R x s
  have hTests := eta_nonneg_and_test dim Ω Z φ hPres hd i E y
  have hm_le : m ≤ eta dim Ω Z φ hPres i E y := by
    obtain ⟨j,k,hjk,hki,a,ha,hEq⟩ := R.valid s
    simpa only [m,hEq] using hTests.2 j k hjk hki a ha
  have hAll (j k : I) (hjk : j ≠ k) (hki : k ≠ i) (a : A) (ha : a ∈ E) :
      d y (C (root j k hjk a) y) ≤ m := by
    obtain ⟨t, ht⟩ := R.covers _ ⟨j,k,hjk,hki,a,ha,rfl⟩
    rw [hamming_comm dim Ω Z y, ← ht]
    apply le_of_tendsto_of_tendsto (test_limit Z hPres R x t) hm
    refine Eventually.of_forall fun n => ?_
    exact Finset.le_sup' (fun t => finiteDist dim Z n
      (roundAction dim Z n (R.unitAt n t) (x n)) (x n)) (Finset.mem_univ (t n))
  have hEta_le : eta dim Ω Z φ hPres i E y ≤ m := by
    unfold eta
    refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
    rintro v (rfl | ⟨j,k,hjk,hki,a,ha,rfl⟩)
    · exact hamming_nonneg dim Ω Z _ _
    · exact hAll j k hjk hki a ha
  exact (le_antisymm hm_le hEta_le) ▸ hm

variable (dim Ω φ)

structure OrbitReps (g₁ g₂ g₃ : G) where
  u₁ : Seqs dim
  u₂ : Seqs dim
  u₃ : Seqs dim
  lift₁ : TracialUnitaryQuotient.q Ω dim u₁ = φ g₁
  lift₂ : TracialUnitaryQuotient.q Ω dim u₂ = φ g₂
  lift₃ : TracialUnitaryQuotient.q Ω dim u₃ = φ g₃

variable {dim Ω φ} {g₁ g₂ g₃ : G} (O : OrbitReps dim Ω φ g₁ g₂ g₃)

def finiteRho (n : ℕ) (x : J n → ZMod 2) : ℝ :=
  finiteDist dim Z n (roundAction dim Z n (O.u₁ n) x + roundAction dim Z n (O.u₂ n) x)
    (roundAction dim Z n (O.u₃ n) x)

theorem finiteRho_zero (n : ℕ) : finiteRho Z O n 0 = 0 := by
  simp only [finiteRho, roundAction_zero, add_zero, finiteDist_self]

theorem finiteRho_nonneg (n : ℕ) (x : J n → ZMod 2) : 0 ≤ finiteRho Z O n x :=
  finiteDist_nonneg dim Z n _ _

theorem finiteRho_limit (x : ∀ n, J n → ZMod 2) :
    Tendsto (fun n => finiteRho Z O n (x n)) Ω
      (𝓝 (pairDefect dim Ω Z φ hPres g₁ g₂ g₃ (point dim Ω Z x))) := by
  let x₁ n := roundAction dim Z n (O.u₁ n) (x n)
  let x₂ n := roundAction dim Z n (O.u₂ n) (x n)
  let x₃ n := roundAction dim Z n (O.u₃ n) (x n)
  have h := finiteDist_limit dim Ω Z (x₁+x₂) x₃
  rw [point_mul,
    show point dim Ω Z x₁ = C g₁ (point dim Ω Z x) from point_roundAction dim Ω Z φ hPres _ _ O.lift₁ x,
    show point dim Ω Z x₂ = C g₂ (point dim Ω Z x) from point_roundAction dim Ω Z φ hPres _ _ O.lift₂ x,
    show point dim Ω Z x₃ = C g₃ (point dim Ω Z x) from point_roundAction dim Ω Z φ hPres _ _ O.lift₃ x] at h
  exact h

end HaltingLCS.SpectralRoots.Section8FiniteTransferDefect
