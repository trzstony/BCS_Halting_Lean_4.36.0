module

public import Papers.LowTotalDegree.BCSHalting.TracialRoundedSignAction
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-! The manuscript's finite sign defect, defined by the exact maximum
over the fixed column generators and the three rounded orbit transports.
The entire defect converges for every sequence of signs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialFiniteCodeDefect

open Filter Topology Matrix CenterSignRounding TracialCenterInvariantL2
open TracialCenterHamming TracialFiniteSignLimit TracialRoundedSignAction
open TracialInvariantSignCorrection
open TracialUnitaryQuotient (GroupQuotient Seqs)

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

variable {L G : Type} [Fintype L] [Nonempty L] [Group G]

structure Reps (φ : G →* GroupQuotient (Ω : Filter ℕ) dim) where
  generator : L → G
  orbitWord : Fin 3 → G
  generatorUnit : L → Seqs dim
  orbitUnit : Fin 3 → Seqs dim
  generator_lift : ∀ s, TracialUnitaryQuotient.q Ω dim (generatorUnit s) = φ (generator s)
  orbit_lift : ∀ j, TracialUnitaryQuotient.q Ω dim (orbitUnit j) = φ (orbitWord j)

variable {dim Ω} {φ : G →* GroupQuotient (Ω : Filter ℕ) dim} (R : Reps dim Ω (L := L) φ)
variable (hPres : PreservesSigns dim Ω Z φ)

def finiteEta (i : ℕ) (a : J i → ZMod 2) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := L)) fun s =>
    finiteDist dim Z i (roundAction dim Z i (R.generatorUnit s i) a) a

def eta (a : Signs dim Ω Z) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := L)) fun s => hamming dim Ω Z
    (conjugateSign dim Ω Z φ hPres (R.generator s) a) a

def finiteRho (i : ℕ) (a : J i → ZMod 2) : ℝ :=
  finiteDist dim Z i
    (roundAction dim Z i (R.orbitUnit 0 i) a + roundAction dim Z i (R.orbitUnit 1 i) a)
    (roundAction dim Z i (R.orbitUnit 2 i) a)

def rho (a : Signs dim Ω Z) : ℝ :=
  pairDefect dim Ω Z φ hPres (R.orbitWord 0) (R.orbitWord 1) (R.orbitWord 2) a

def coordinateDefect (i : ℕ) (a : J i → ZMod 2) : ℝ :=
  finiteEta Z R i a + finiteRho Z R i a

def delta (a : Signs dim Ω Z) : ℝ := eta Z R hPres a + rho Z R hPres a

theorem finiteEta_nonneg (i : ℕ) (a : J i → ZMod 2) : 0 ≤ finiteEta Z R i a := by
  let s : L := Classical.choice inferInstance
  unfold finiteEta
  exact (finiteDist_nonneg dim Z i (roundAction dim Z i (R.generatorUnit s i) a) a).trans
    (Finset.le_sup' (fun t => finiteDist dim Z i (roundAction dim Z i (R.generatorUnit t i) a) a)
      (Finset.mem_univ s))

theorem eta_nonneg (a : Signs dim Ω Z) : 0 ≤ eta Z R hPres a := by
  let s : L := Classical.choice inferInstance
  unfold eta
  exact (hamming_nonneg dim Ω Z (conjugateSign dim Ω Z φ hPres (R.generator s) a) a).trans
    (Finset.le_sup' (fun t => hamming dim Ω Z
      (conjugateSign dim Ω Z φ hPres (R.generator t) a) a) (Finset.mem_univ s))

theorem eta_upper (a : Signs dim Ω Z) (s : L) :
    hamming dim Ω Z (conjugateSign dim Ω Z φ hPres (R.generator s) a) a ≤
      eta Z R hPres a :=
  Finset.le_sup' (fun t => hamming dim Ω Z
    (conjugateSign dim Ω Z φ hPres (R.generator t) a) a) (Finset.mem_univ s)

omit [Fintype L] [Nonempty L] in
theorem finiteRho_nonneg (i : ℕ) (a : J i → ZMod 2) : 0 ≤ finiteRho Z R i a :=
  finiteDist_nonneg dim Z i _ _

omit [Fintype L] [Nonempty L] in
theorem rho_nonneg (a : Signs dim Ω Z) : 0 ≤ rho Z R hPres a :=
  hamming_nonneg dim Ω Z _ _

theorem coordinateDefect_nonneg (i : ℕ) (a : J i → ZMod 2) : 0 ≤ coordinateDefect Z R i a :=
  add_nonneg (finiteEta_nonneg Z R i a) (finiteRho_nonneg Z R i a)

theorem coordinateDefect_zero (i : ℕ) : coordinateDefect Z R i 0 = 0 := by
  have he : finiteEta Z R i 0 = 0 := by
    unfold finiteEta
    simp only [roundAction_zero, finiteDist_self]
    exact Finset.sup'_const (Finset.univ_nonempty (α := L)) _
  have hr : finiteRho Z R i 0 = 0 := by
    simp only [finiteRho, roundAction_zero, add_zero, finiteDist_self]
  rw [coordinateDefect, he, hr, add_zero]

theorem finiteEta_limit (a : ∀ i, J i → ZMod 2) :
    Tendsto (fun i => finiteEta Z R i (a i)) Ω
      (𝓝 (eta Z R hPres (point dim Ω Z a))) := by
  unfold finiteEta eta
  apply Tendsto.finset_sup'_nhds_apply (Finset.univ_nonempty (α := L))
  intro s _
  have h := finiteDist_limit dim Ω Z (fun i => roundAction dim Z i (R.generatorUnit s i) (a i)) a
  rwa [point_roundAction dim Ω Z φ hPres _ _ (R.generator_lift s)] at h

omit [Fintype L] [Nonempty L] in
theorem finiteRho_limit (a : ∀ i, J i → ZMod 2) :
    Tendsto (fun i => finiteRho Z R i (a i)) Ω
      (𝓝 (rho Z R hPres (point dim Ω Z a))) := by
  let b (j : Fin 3) i := roundAction dim Z i (R.orbitUnit j i) (a i)
  have he (j : Fin 3) : point dim Ω Z (b j) =
      conjugateSign dim Ω Z φ hPres (R.orbitWord j) (point dim Ω Z a) :=
    point_roundAction dim Ω Z φ hPres _ _ (R.orbit_lift j) a
  have h := finiteDist_limit dim Ω Z (b 0 + b 1) (b 2)
  rw [point_mul, he, he, he] at h
  exact h

theorem coordinateDefect_limit (a : ∀ i, J i → ZMod 2) :
    Tendsto (fun i => coordinateDefect Z R i (a i)) Ω
      (𝓝 (delta Z R hPres (point dim Ω Z a))) :=
  (finiteEta_limit Z R hPres a).add (finiteRho_limit Z R hPres a)

end Papers.LowTotalDegree.BCSHalting.TracialFiniteCodeDefect
