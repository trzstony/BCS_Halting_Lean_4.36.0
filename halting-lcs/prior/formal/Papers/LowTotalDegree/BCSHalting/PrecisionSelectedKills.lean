module

public import Papers.LowTotalDegree.BCSHalting.CornerProjectedBudget
public import Papers.LowTotalDegree.BCSHalting.PrecisionExpandedCenter
public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequence
import Mathlib.Tactic

/-! Pay for the four actual input equations once in the common selection
budget. In the same selected polar component the roots for the input
equation germs then act by the identity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedKills

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open MatrixMachineSubgroups MatrixRationalSOSSearch MatrixSOSKazhdanInputs
open PrecisionCanonicalWords PrecisionCompiledConsequences PrecisionCountersequence
open PrecisionCircuitAction PrecisionGermGates PrecisionFiniteCompiler PrecisionMachineChecks
open PrecisionGateLists PrecisionTransvectionLists PrecisionTableAction PrecisionPolarAction
open PrecisionTripleBudget CornerBasisTransfer CornerWordTransport CornerWordLocalEnvelope
open CornerProjectedBudget UniformWordProjections SlofstraSixRows TracialUnitaryQuotient
open BaseNormalClosureCertificate FiniteMatrixSpecialization
open FourRelatorCompiler (Generator)
open HaltingGroupWitness (Word value value_wordInverse wordInverse value_append)
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀)

abbrev N (a : ℕ → Counterexample n h M₀) := fun i => (a i).dim
abbrev k (a : ℕ → Counterexample n h M₀) := fun i => (a i).k
abbrev f (a : ℕ → Counterexample n h M₀) :=
  fun i => TableauPeriodicAlgebra.equationsOf M₀ (a i).input
abbrev w : ℕ → RelatorExpr Generator := fun _ => FourRelatorCompiler.witness
local notation "M" i => Matrix (Fin (N a i)) (Fin (N a i)) ℂ

def killToken (i : ℕ) (j : Fin 4) : Token n (f a) w (k a) i :=
  ⟨canonicalKill (n + 1) (f a i j), canonicalKill_mem n (k a i) (a i).hk (f a i) (w i) j⟩

def measuredKill (i : ℕ) (j : Fin 4) : unitary (M i) :=
  measured n (a i).unitary (killToken a i j).val

theorem killBridge_checked (i : ℕ) (j : Fin 4) :
    killBridge (n + 1) (f a i j) ∈
      (output (a i).hk (setup n (k a i) (f a i) (w i)) h).1 := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨f a i j, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩

theorem measuredKill_bound (i : ℕ) (j : Fin 4) :
    hsDistance (measuredKill a i j) 1 ≤ 2 * error (a i) := by
  have hb := (a i).passes.1 _ (killBridge_checked a i j)
  let uk := value (a i).unitary (killWord (n + 1) (f a i j))
  let uc := measuredKill a i j
  change hsDistance (value (a i).unitary (killBridge (n + 1) (f a i j))) 1 ≤ error (a i) at hb
  rw [killBridge, value_append, value_wordInverse] at hb
  change hsDistance (uk * uc⁻¹) 1 ≤ _ at hb
  rw [hs_mul_inv_one, hsDistance_symm] at hb
  change hsDistance uc 1 ≤ _
  have hkill : hsDistance uk 1 ≤ error (a i) := (a i).passes.2 j
  exact (hsDistance_triangle uc uk 1).trans ((add_le_add hb hkill).trans_eq (by ring))

def killResidual (i : ℕ) (j : Fin 4) : M i := (measuredKill a i j : M i) - 1

theorem killResidual_average (l : Filter ℕ) (hk : Tendsto (k a) l atTop) :
    Tendsto (fun i => (∑ j : Fin 4, ‖killResidual a i j‖ ^ 2) / (N a i : ℝ)) l (𝓝 0) := by
  have ht := ((error_tendsto a hk).const_mul (2 : ℝ)).pow 2
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0)] at ht
  simp_rw [Finset.sum_div]
  suffices hterm : ∀ j : Fin 4,
      Tendsto (fun i => ‖killResidual a i j‖ ^ 2 / (N a i : ℝ)) l (𝓝 0) by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  intro j
  have hh : Tendsto (fun i => hsDistance (measuredKill a i j) 1 ^ 2) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => sq_nonneg _) (fun i =>
        pow_le_pow_left₀ (distance_nonneg _ _) (measuredKill_bound a i j) 2)
  simpa only [hsDistance, div_pow, Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg _),
    killResidual, OneMemClass.coe_one] using hh

def equationGerm (l : Filter ℕ) (j : Fin 4) : S l (f a) w :=
  ⟨(fun i => (f a i j).polynomial), relation_mem (f a) w l j⟩

def equationRoot (l : Filter ℕ) (j : Fin 4) : R l (n + 1) (f a) w :=
  (killIndex (n + 1), equationGerm a l j)

theorem killToken_actual (i : ℕ) (j : Fin 4) :
    value (pValue (n + 1)) (killToken a i j).val =
      topEmbed (n + 1)
        (transvectionUnit _ _ (killIndex (n + 1)).property (f a i j).polynomial) := by
  have hpoly : algebraEquiv.symm (ExecutableFreePolynomial.value (evaluate (f a i j))) =
      (f a i j).polynomial := by
    apply algebraEquiv.injective
    rw [algebraEquiv.apply_symm_apply, polynomial_to_model, evaluate_exact]
  have he := congrArg Subtype.val (canonicalP_spec (n + 1)
    (elementaryWord (n + 1) (killIndex (n + 1)) (evaluate (f a i j))))
  change value (pValue (n + 1)) (canonicalKill (n + 1) (f a i j)) =
    value (pValue (n + 1))
      (elementaryWord (n + 1) (killIndex (n + 1)) (evaluate (f a i j))) at he
  change value (pValue (n + 1)) (canonicalKill (n + 1) (f a i j)) = _
  rw [he, elementaryWord_value, hpoly, topEmbed_single]

variable {Y : ℕ → Type} [∀ i, Fintype (Y i)]

def killCost (q : (i : ℕ) → Y i → M i) : (i : ℕ) → Y i → ℝ :=
  cost q (killResidual a)

theorem killCost_weighted_tendsto (l : Filter ℕ) (hk : Tendsto (k a) l atTop)
    (q : (i : ℕ) → Y i → M i) (hq : ∀ i, Partition (q i)) (hn : ∀ i y, q i y ≠ 0) :
    Tendsto (fun i => ∑ y, mass (q i y) * killCost a q i y) l (𝓝 0) := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  apply (killResidual_average a l hk).congr
  intro i
  exact (weighted_cost q (killResidual a) i (hq i) (fun y =>
    (trace_pos q i y (hq i) (hn i y)).ne')).symm

theorem equation_killed_in_selected (l : Filter ℕ)
    (q : (i : ℕ) → Y i → M i) (hq : ∀ i, Partition (q i)) (hn : ∀ i y, q i y ≠ 0)
    (y : (i : ℕ) → Y i) (B : ∀ i, CornerCoordinates (q i (y i)))
    (V : ∀ i, Token n (f a) w (k a) i → CornerUnitary (q i (y i)))
    (ε : ℕ → ℝ) (hε : Tendsto ε l (𝓝 0))
    (hpol : ∀ i t, ‖(measured n (a i).unitary t.val : M i) * q i (y i) - (V i t).val‖ /
      Real.sqrt (q i (y i)).trace.re ≤ ε i)
    (hc : Tendsto (fun i => killCost a q i (y i)) l (𝓝 0))
    (g : S l (f a) w → ℕ → A) (hg : ∀ x, (g x : Germ l A) = x.val)
    (ρ : ElementaryGermAction.EL (n := Fin (n + 1 + 3)) l (S l (f a) w) →*
      GroupQuotient l (fun i => rank (B i)))
    (hρ : ∀ r : R l (n + 1) (f a) w, ρ (ElementaryGermAction.root l (S l (f a) w) r) =
      TracialUnitaryQuotient.q l (fun i => rank (B i)) (fun i =>
        read n (f a) w (k a) (fun t => rank (B t)) (fun t b => cornerUnitary (B t) (V t b)) i
          (ElementaryGermAction.generator l (S l (f a) w) g r i))) (j : Fin 4) :
    ρ (ElementaryGermAction.root l (S l (f a) w) (equationRoot a l j)) = 1 := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  have ht (i : ℕ) : 0 < (q i (y i)).trace.re := trace_pos q i (y i) (hq i) (hn i (y i))
  have hc0 := projected_norm_tendsto l q (killResidual a) y ht hc j
  have hϕ := hε.add hc0
  simp only [add_zero] at hϕ
  have ht0 : Tendsto (fun i => hsDistance (cornerUnitary (B i) (V i (killToken a i j))) 1)
      l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hϕ
      (fun _ => distance_nonneg _ _)
    intro i
    let Q := q i (y i)
    let F := (V i (killToken a i j)).val
    let U := (measuredKill a i j : M i)
    change hsDistance (cornerUnitary (B i) (V i (killToken a i j))) 1 ≤
      ε i + ‖killResidual a i j * Q‖ / Real.sqrt Q.trace.re
    rw [← unitary_identity (B i) ((hq i).pos (y i)).isHermitian ((hq i).idem (y i)),
      hsDistance_corners (B i) (ht i) (a i).dim_pos]
    change ‖F - Q‖ / Real.sqrt Q.trace.re ≤ ε i + ‖(U - 1) * Q‖ / Real.sqrt Q.trace.re
    have he : F - Q = (F - U * Q) + (U - 1) * Q := by
      rw [Matrix.sub_mul, one_mul, sub_add_sub_cancel]
    rw [he]
    apply (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
    rw [add_div, norm_sub_rev]
    exact add_le_add (hpol i (killToken a i j)) le_rfl
  rw [hρ]
  apply (q_eq_one_iff l _ _).2
  apply ht0.congr'
  have hh : (g (equationGerm a l j)) =ᶠ[l] (fun i => (f a i j).polynomial) :=
    Germ.coe_eq.mp (hg (equationGerm a l j))
  filter_upwards [hh] with i hi
  have hel := killToken_actual a i j
  rw [← hi] at hel
  exact congrArg (fun u => hsDistance u 1)
    (read_of_word n (f a) w (k a) _ (fun t b => cornerUnitary (B t) (V t b))
      i _ (killToken a i j) hel).symm

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedKills
