module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHComponent
public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnGerm
public import Papers.LowTotalDegree.BCSHalting.TracialLocalCommutant
import Mathlib.Tactic

/-! Pass locH to an actual germ root on supported corner contractions.
The proof uses rank normalization on each corner and eventual
availability of the actual root from the compiler table. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHRootConjugation

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills PrecisionTableAction
open PrecisionKilledComponent PrecisionColumnLocal PrecisionCircuitAction PrecisionGermGates
open PrecisionSetupInterface PrecisionTransvectionLists PrecisionGateLists
open PrecisionHSelected UniformWordProjections
open CenterSignRounding CornerBasisTransfer CornerCoordinateMatrix CornerWordTransport
open CornerLocalConjugation FiniteMatrixSpecialization
open TracialMatrixQuotient TracialQuotientAction TracialLocalCommutant
open HaltingGroupWitness (value)
open PrimitiveGaussianCodes (ratValue)
open scoped Topology BigOperators Matrix.Norms.Frobenius ComplexOrder

section Corner

variable {m : Type} [Fintype m] [DecidableEq m]
variable {Q : Matrix m m ℂ} (B : CornerCoordinates Q)

theorem corner_adjoint (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (U : CornerUnitary Q) :
    cornerUnitary B (adjointCorner hQ U) = (cornerUnitary B U)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← unitary_product]
  have ext_val (V W : CornerUnitary Q) (h : V.val = W.val) : V = W := by
    cases V
    cases W
    cases h
    rfl
  have h : product U (adjointCorner hQ U) = identity Q hQ hQQ := ext_val _ _ U.cogram
  rw [h, unitary_identity]

end Corner

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a l A s)

abbrev dims (i : ℕ) := CornerBasisTransfer.rank (C.coords i)
abbrev cut (i : ℕ) := Q a A s i (C.y i)
abbrev P (i : ℕ) (t : Token n (f a) w (k a) i) := cornerUnitary (C.coords i) (C.polar i t)

variable (H : ∀ i, HGen n → CornerUnitary (cut a l A s C i))

abbrev Hseq (j : HGen n) : TracialUnitaryQuotient.Seqs (dims a l A s C) :=
  fun i => cornerUnitary (C.coords i) (H i j)

abbrev Himage (j : HGen n) : RingQuotient (dims a l A s C) l :=
  q _ l (unitaryMatrix _ (Hseq a l A s C H j))

abbrev Root := R l (n + 1) (f a) w

abbrev rootSeq (r : Root a l) : TracialUnitaryQuotient.Seqs (dims a l A s C) :=
  fun i => read n (f a) w (k a) (dims a l A s C) (P a l A s C) i
    (ElementaryGermAction.generator l (S l (f a) w) C.germRep r i)

omit [∀ i, Fintype (Y i)] in
/-- Every actual gate-germ root is represented by a tested token on a
large set, without restricting the root to the first-column subgroup. -/
theorem eventually_token (hk : Tendsto (k a) l atTop) (r : Root a l) :
    ∀ᶠ i in l, ∃ t : Token n (f a) w (k a) i, rootSeq a l A s C r i = P a l A s C i t := by
  filter_upwards [PrecisionColumnGerm.available_germ a l A s C hk r.2] with i hi
  obtain ⟨p, hp, he⟩ := hi
  let t : Token n (f a) w (k a) i := ⟨canonicalP (n + 1) (elementaryWord (n + 1) r.1 p),
    top_elementary n (k a i) (a i).hk (f a i) (w i) r.1 p hp⟩
  refine ⟨t, read_of_word n (f a) w (k a) _ _ i _ t ?_⟩
  have hword := congrArg Subtype.val (canonicalP_spec (n + 1) (elementaryWord (n + 1) r.1 p))
  change value (pValue (n + 1)) t.val = value (pValue (n + 1)) (elementaryWord (n + 1) r.1 p)
    at hword
  rw [hword, elementaryWord_value, he]
  change _ = topEmbed (n + 1) (transvectionUnit r.1.val.1 r.1.val.2 r.1.property (C.germRep r.2 i))
  rw [topEmbed_single]

omit [∀ i, Fintype (Y i)] in
theorem norm_coords_test (i : ℕ) (X : Test (cut a l A s C i))
    (V : CornerUnitary (cut a l A s C i)) :
    norm₂ (dims a l A s C) i (comm (cornerUnitary (C.coords i) V).val (coords (C.coords i) X.val)) =
      locNorm (cut a l A s C i) V.val X.val :=
  coords_comm_norm (C.coords i) X.val X.left X.right V

set_option synthInstance.maxHeartbeats 280000 in
-- Resolve the tracial algebra instance before elaborating the exact inner action.
set_option maxHeartbeats 1100000 in
-- Keep the dependent quotient dimension opaque during the polar comparison.
theorem root_conjugate_commutes (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0))
    (hLoc : ∀ i (g : Token n (f a) w (k a) i) (j : HGen n) (X : Test (cut a l A s C i)),
      locNorm (cut a l A s C i) ((C.polar i g).val * (H i j).val * (C.polar i g).valᴴ) X.val ^ 2 ≤
        (ratValue h.Cₕ : ℝ) *
          (∑ t, locNorm (cut a l A s C i) (H i t).val X.val ^ 2) + η i)
    (r : Root a l) (j : HGen n)
    (X : ∀ i, Test (cut a l A s C i)) (Z : BSeq (dims a l A s C))
    (hZ : ∀ i, Z.val i = coords (C.coords i) (X i).val)
    (hComm : ∀ t, Commute (Himage a l A s C H t) (q (dims a l A s C) l Z)) :
    let g := C.action (ElementaryGermAction.root l (S l (f a) w) r)
    Commute (TracialQuotientAction.inner (embedUnits (dims a l A s C) l g)
      (Himage a l A s C H j))
      (q (dims a l A s C) l Z) := by
  let d := dims a l A s C
  let R₀ := rootSeq a l A s C r
  let U := Hseq a l A s C H
  let A₀ := R₀ * U j * R₀⁻¹
  have hA : q d l (unitaryMatrix d A₀) =
      TracialQuotientAction.inner (embedUnits d l (TracialUnitaryQuotient.q l d R₀))
        (q d l (unitaryMatrix d (U j))) := by
    rw [TracialActionGeometry.exactAction_mk_apply]
    rfl
  have hAction : C.action (ElementaryGermAction.root l (S l (f a) w) r) =
      TracialUnitaryQuotient.q l d R₀ := C.action_exact r
  dsimp only
  rw [hAction, ← hA]
  apply localized_commute d l (fun t => unitaryMatrix d (U t)) Z (unitaryMatrix d A₀) η
    hComm hη (ratValue h.Cₕ : ℝ)
  filter_upwards [eventually_token a l A s C hk r] with i hi
  obtain ⟨g, hg⟩ := hi
  let q₀ := cut a l A s C i
  let hQ := ((hp i).pos (C.y i)).isHermitian
  let hQQ := (hp i).idem (C.y i)
  let V := product (product (C.polar i g) (H i j)) (adjointCorner hQ (C.polar i g))
  change R₀ i = P a l A s C i g at hg
  have hV : A₀ i = cornerUnitary (C.coords i) V := by
    change R₀ i * U j i * (R₀ i)⁻¹ = _
    rw [hg]
    unfold V
    rw [unitary_product, unitary_product, corner_adjoint _ hQ hQQ]
  change norm₂ d i (comm (A₀ i).val (Z.val i)) ^ 2 ≤
    (ratValue h.Cₕ : ℝ) * localEnergy d (fun t => unitaryMatrix d (U t)) Z i + η i
  rw [hV, hZ i, norm_coords_test a l A s C i (X i) V]
  have hE : localEnergy d (fun t => unitaryMatrix d (U t)) Z i =
      ∑ t, locNorm q₀ (H i t).val (X i).val ^ 2 := by
    unfold localEnergy
    apply Finset.sum_congr rfl
    intro t _
    change norm₂ d i (comm (cornerUnitary (C.coords i) (H i t)).val (Z.val i)) ^ 2 = _
    rw [hZ i, norm_coords_test a l A s C]
  rw [hE]
  exact hLoc i g j (X i)

end Papers.LowTotalDegree.BCSHalting.PrecisionHRootConjugation
