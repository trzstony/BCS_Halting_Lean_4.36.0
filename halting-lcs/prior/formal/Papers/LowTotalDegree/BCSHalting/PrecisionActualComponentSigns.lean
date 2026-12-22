module

public import Papers.LowTotalDegree.BCSHalting.PrecisionActualSignCovariance
public import Papers.LowTotalDegree.BCSHalting.PrecisionConstantGerm
import Mathlib.Tactic

/-! One selected detecting component simultaneously carries the exact
binary generator identities, the column-zero generator identities, the
detecting conjugation, all four kills, and the uniform column slack.
The only signs supplied externally are the finite-center representatives. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionActualComponentSigns

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionTableAction PrecisionColumnGerm
open PrecisionSelectedKills PrecisionComponentSigns PrecisionKilledComponent
open PrecisionActualSignCovariance
open MatrixSOSKazhdanInputs CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized
open UniformWordProjections CornerWordLocalEnvelope CornerBasisTransfer
open CornerSignIdentities CornerSelectedCovariance
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration WeightedExpansionMasks
open TracialUnitaryQuotient WeightedAlmostErgodic
open HaltingGroupWitness (value)
open scoped Topology BigOperators Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)

abbrev Test (n : ℕ) := (RootIndex n × HSign n) ⊕ (POneLetter (n + 1) ⊕ Unit)

def tokens (i : ℕ) : Test n → Token n (f a) w (k a) i
  | .inl (ij, _) => letterToken a (ij, 0) i
  | .inr (.inl s) => letterToken a s.val i
  | .inr (.inr _) => markToken a i

def source (Z : HSign n → Seqs (N a)) : Test n → Seqs (N a)
  | .inl (_, j) => Z j
  | .inr (.inl _) => Z 0
  | .inr (.inr _) => Z (topThree (n + 1) 1)

def target (Z : HSign n → Seqs (N a)) (W : Seqs (N a)) : Test n → Seqs (N a)
  | .inl (ij, j) => if ij.val.2 = j then Z j * Z ij.val.1 else Z j
  | .inr (.inl _) => Z 0
  | .inr (.inr _) => Z (topThree (n + 1) 1) * W

theorem ambient_tests (hk : Tendsto (k a) l atTop) (Z : HSign n → Seqs (N a)) (W : Seqs (N a))
    (hZ : represented a l hk Z)
    (hW : q l (N a) W = q l (N a) (fun i => value (a i).unitary (markedWord (n + 1))))
    (r : Test n) :
    let u := q l (N a) (fun i => selector a r i (tokens a))
    u * q l (N a) (source a Z r) = q l (N a) (target a Z W r) * u := by
  rcases r with ⟨ij, j⟩ | s | r
  · exact binary_covariance a l hk Z hZ ij j
  · exact column_invariant a l hk Z hZ s
  · exact marked_covariance a l hk _ W (hZ _) hW

variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)

abbrev selected (hp : ∀ i, Partition (Q a A s i)) (C : Component a l A s)
    (W : Seqs (N a)) (hW : ∀ i y, Commute (W i : CMat (N a) i) (Q a A s i y)) :
    GroupQuotient l (fun i => CornerBasisTransfer.rank (C.coords i)) :=
  q l _ (restricted (Q a A s) C.y hp C.coords W (fun i => hW i (C.y i)))

abbrev act (C : Component a l A s) (r : Test n) :
    GroupQuotient l (fun i => CornerBasisTransfer.rank (C.coords i)) :=
  q l _ (fun i => cornerUnitary (C.coords i) (C.polar i (tokens a i r)))

open PrecisionConstantGerm PrecisionGermGates PrecisionCircuitAction
open FiniteMatrixSpecialization MatrixMachineSubgroups

omit [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] in
/-- A token evaluated at an actual constant root gives that very root of the
selected gate-germ representation. -/
theorem act_of_value (C : Component a l A s) (r : Test n) (ij : RootIndex n)
    (x : MatrixMachineWitness.A)
    (hv : ∀ i, value (pValue (n + 1)) (tokens a i r).val =
      transvectionUnit (top (n + 1) ij.val.1) (top (n + 1) ij.val.2)
        ((top (n + 1)).injective.ne ij.property) x) :
    act a l A s C r = C.action (ElementaryGermAction.root l (S l (f a) w)
      (ij, constantCoeff l (f a) w x)) := by
  let R₀ : R l (n + 1) (f a) w := (ij, constantCoeff l (f a) w x)
  change act a l A s C r = C.action (ElementaryGermAction.root l (S l (f a) w) R₀)
  symm
  rw [C.action_exact]
  apply (q_eq_iff l _ _ _).2
  have he : C.germRep R₀.2 =ᶠ[l] (fun _ => x) :=
    Germ.coe_eq.mp (C.rep_exact R₀.2)
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with i hi
  let g := ElementaryGermAction.generator l (S l (f a) w) C.germRep R₀ i
  have hval : value (pValue (n + 1)) (tokens a i r).val = topEmbed (n + 1) g := by
    rw [hv]
    change _ = topEmbed (n + 1)
      (transvectionUnit ij.val.1 ij.val.2 ij.property (C.germRep R₀.2 i))
    rw [hi, topEmbed_single]
  change 0 = SlofstraSixRows.hsDistance
    (read n (f a) w (k a) _ (fun t b => cornerUnitary (C.coords t) (C.polar t b)) i g)
    (cornerUnitary (C.coords i) (C.polar i (tokens a i r)))
  rw [read_of_word n (f a) w (k a) _ _ _ _ _ hval, distance_self]

set_option maxHeartbeats 850000 in
-- Maxima for the growing column lists and the finite sign list use the same selected block.
theorem exists_component_with_actual_signs [NeBot l] (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    (hboundary : Tendsto (fun i => ∑ y, boundary (walk a A i) (s i y)) l (𝓝 0))
    (ex : (i : ℕ) → Finset (Y i)) {c : ℝ}
    (hex : ∀ i y, y ∉ ex i →
      Expands (μ (A i)) (fun T => boundary (walk a A i) (cutBits T)) c
        (univ.filter (fun j => s i y j = true)))
    (hEx : Tendsto (fun i => WeightedCutGreedy.mass (fun y => mass (Q a A s i y))
      (ex i)) l (𝓝 0))
    (other : (i : ℕ) → Y i → ℝ) (ho : ∀ i y, 0 ≤ other i y)
    (hOtherMean : Tendsto (fun i => ∑ y, mass (Q a A s i y) * other i y) l (𝓝 0))
    (Z : HSign n → Seqs (N a)) (W : Seqs (N a))
    (hZ : represented a l hk Z)
    (hW : q l (N a) W = q l (N a) (fun i => value (a i).unitary (markedWord (n + 1))))
    (hCZ : ∀ j i y, Commute (Z j i : CMat (N a) i) (Q a A s i y))
    (hCW : ∀ i y, Commute (W i : CMat (N a) i) (Q a A s i y))
    (hSq : ∀ j, Z j * Z j = 1) :
    ∃ (ρ : (i : ℕ) → Y i → ℝ) (C : Component a l A s),
      LocalBound a A s ρ ∧ Tendsto (fun i => ρ i (C.y i)) l (𝓝 0) ∧
      Tendsto (fun i => other i (C.y i)) l (𝓝 0) ∧
      (∀ᶠ i in l, C.y i ∉ ex i) ∧
      (∀ᶠ i in l, Expands (μ (A i)) (fun T => boundary (walk a A i) (cutBits T)) c
        (univ.filter (fun j => s i (C.y i) j = true))) ∧
      Tendsto (fun i => boundary (walk a A i) (s i (C.y i)) /
        cutMass (μ (A i)) (s i (C.y i))) l (𝓝 0) ∧
      let z := fun j => selected a l A s hp C (Z j) (hCZ j)
      let v := act a l A s C
      (∀ ij j, v (.inl (ij, j)) * z j * (v (.inl (ij, j)))⁻¹ =
        if ij.val.2 = j then z j * z ij.val.1 else z j) ∧
      (∀ t, Commute (v (.inr (.inl t))) (z 0)) ∧
      (∀ j, z j * z j = 1) ∧
      let r : Test n := .inr (.inr ())
      v r * z (topThree (n + 1) 1) * (v r)⁻¹ * z (topThree (n + 1) 1) ≠ 1 := by
  have hs (r : Test n) (i : ℕ) (y : Y i) :
      Commute (source a Z r i : CMat (N a) i) (Q a A s i y) := by
    rcases r with ⟨ij, j⟩ | t | u
    · exact hCZ j i y
    · exact hCZ 0 i y
    · exact hCZ (topThree (n + 1) 1) i y
  have ht (r : Test n) (i : ℕ) (y : Y i) :
      Commute (target a Z W r i : CMat (N a) i) (Q a A s i y) := by
    rcases r with ⟨ij, j⟩ | t | u
    · by_cases e : ij.val.2 = j
      · rw [show target a Z W (.inl (ij, j)) = Z j * Z ij.val.1 from ite_eq_left e]
        exact (hCZ j i y).mul_left (hCZ ij.val.1 i y)
      · rw [show target a Z W (.inl (ij, j)) = Z j from ite_eq_right e]
        exact hCZ j i y
    · exact hCZ 0 i y
    · exact (hCZ (topThree (n + 1) 1) i y).mul_left (hCW i y)
  obtain ⟨ρ, C, hLocal, hSlack, hOther, hy, hExpand, hExit, hDetect, hCov⟩ :=
    exists_component_and_signs a l A s hk hp hn hboundary ex hex hEx other ho hOtherMean
      W hCW hW (tokens a) (source a Z) (target a Z W) hs ht (ambient_tests a l hk Z W hZ hW)
  let z := fun j => selected a l A s hp C (Z j) (hCZ j)
  let v := act a l A s C
  let d := fun i => CornerBasisTransfer.rank (C.coords i)
  have product_image (x y : Seqs (N a))
      (hx : ∀ i y, Commute (x i : CMat (N a) i) (Q a A s i y))
      (hy : ∀ i x, Commute (y i : CMat (N a) i) (Q a A s i x)) :
      selected a l A s hp C (x * y) (fun i t => (hx i t).mul_left (hy i t)) =
        selected a l A s hp C x hx * selected a l A s hp C y hy := by
    change q l d (restricted (Q a A s) C.y hp C.coords (x * y) _) = _
    rw [restricted_mul, map_mul]
  have hInvol (j : HSign n) : z j * z j = 1 := by
    rw [← product_image (Z j) (Z j) (hCZ j) (hCZ j)]
    have h₁ : restricted (Q a A s) C.y hp C.coords (Z j * Z j)
        (fun i => (hCZ j i (C.y i)).mul_left (hCZ j i (C.y i))) = 1 := by
      have hrec (U : Seqs (N a)) (hU : ∀ i, Commute (U i : CMat (N a) i) (Q a A s i (C.y i)))
          (e : U = 1) : restricted (Q a A s) C.y hp C.coords U hU = 1 := by
        subst U
        exact restricted_one _ _ _ _
      exact hrec _ _ (hSq j)
    change q l d (restricted (Q a A s) C.y hp C.coords (Z j * Z j) _) = 1
    rw [h₁, map_one]
  refine ⟨ρ, C, hLocal, hSlack, hOther, hy, hExpand, hExit, ?_, ?_, hInvol, ?_⟩
  · intro ij j
    let r : Test n := .inl (ij, j)
    have hc := hCov r
    have sel_congr (x y : Seqs (N a))
        (hx : ∀ i t, Commute (x i : CMat (N a) i) (Q a A s i t))
        (hy : ∀ i t, Commute (y i : CMat (N a) i) (Q a A s i t)) (e : x = y) :
        selected a l A s hp C x hx = selected a l A s hp C y hy := by subst y; rfl
    change v r * z j * (v r)⁻¹ = selected a l A s hp C (target a Z W r) (ht r) at hc
    by_cases e : ij.val.2 = j
    · have hsel := sel_congr (target a Z W r) (Z j * Z ij.val.1) (ht r)
        (fun i t => (hCZ j i t).mul_left (hCZ ij.val.1 i t)) (ite_eq_left e)
      rw [hsel, product_image] at hc
      simpa only [ite_eq_left e] using hc
    · have hsel := sel_congr (target a Z W r) (Z j) (ht r) (hCZ j) (ite_eq_right e)
      rw [hsel] at hc
      simpa only [ite_eq_right e] using hc
  · intro t
    have hc := hCov (.inr (.inl t))
    change v (.inr (.inl t)) * z 0 * (v (.inr (.inl t)))⁻¹ = z 0 at hc
    exact mul_inv_eq_iff_eq_mul.mp hc
  · let r : Test n := .inr (.inr ())
    let j : HSign n := topThree (n + 1) 1
    have hc := hCov r
    change v r * z j * (v r)⁻¹ = selected a l A s hp C
      (Z j * W) (fun i t => (hCZ j i t).mul_left (hCW i t)) at hc
    change v r * z j * (v r)⁻¹ * z j ≠ 1
    rw [hc, product_image (Z j) W (hCZ j) hCW]
    intro hEq
    apply hDetect
    change selected a l A s hp C W hCW = 1
    have hinv : (z j)⁻¹ = z j := (eq_inv_of_mul_eq_one_right (hInvol j)).symm
    have he := congrArg (fun x => (z j)⁻¹ * x * (z j)⁻¹) hEq
    rw [mul_one, hinv, hInvol] at he
    let x := selected a l A s hp C W hCW
    change z j * (z j * x * z j) * z j = 1 at he
    calc
      x = (z j * z j) * x * (z j * z j) := by rw [hInvol, one_mul, mul_one]
      _ = z j * (z j * x * z j) * z j := by simp only [mul_assoc]
      _ = 1 := he

end Papers.LowTotalDegree.BCSHalting.PrecisionActualComponentSigns
