module
public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnLocal
public import Papers.LowTotalDegree.BCSHalting.PrecisionKilledComponent
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
import Mathlib.Tactic

/-! Passing the fixed free-algebra column-stabilizer energy estimate to
all growing gate roots. In particular, a sequence of nonconstant gate
coefficients need not itself define an element of the fixed group P₁. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionColumnGerm

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills PrecisionTableAction
open PrecisionKilledComponent PrecisionColumnLocal PrecisionCircuitAction PrecisionGermGates
open PrecisionCanonicalCenterRoots PrecisionTripleBudget PrecisionGateLists PrecisionPOneWords
open PrecisionTransvectionLists
open MatrixSOSKazhdanInputs MatrixRationalSOSSearch FiniteMatrixSpecialization
open CenterSignRounding UniformWordProjections CornerProjectedBudget
open CornerBasisTransfer CornerCoordinateMatrix CornerWordLocalEnvelope
open TracialMatrixQuotient TracialQuotientAction TracialActionGeometry
open HaltingGroupWitness (value value_cons value_nil)
open PrimitiveGaussianCodes (ratValue)
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
local notation "M" i => Matrix (Fin (N a i)) (Fin (N a i)) ℂ

/-- Each bounded real function on a block is an admissible test. -/
def testCenter (i : ℕ) (y : Y i) (F : J i → ℝ) (hF : ∀ j, |F j| ≤ 1)
    (hf : ∀ j, s i y j = false → F j = 0) : Test (Q a A s i y) := by
  let b := WeightedCutHilbert.indicator (s i y)
  let X := form (A i) F
  have hs := CenterPolarFixed.form_supported (A i) (s i y) F hf
  have h0 (j : J i) : 0 ≤ b j - F j * F j := by
    cases hj : s i y j
    · simp [b, WeightedCutHilbert.indicator, hj, hf j hj]
    · have hs := mul_le_mul_of_nonneg_right (hF j) (abs_nonneg (F j))
      simp only [← pow_two, sq_abs, one_mul] at hs
      simp only [b, WeightedCutHilbert.indicator, hj, ite_true]
      nlinarith only [hs, hF j]
  let g : J i → ℝ := fun j => Real.sqrt (b j - F j * F j)
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (form (A i) g)
  rw [(form_hermitian (A i) g).eq, form_mul,
    show (fun j => g j * g j) = (fun j => b j - F j * F j) from
      funext (fun j => Real.mul_self_sqrt (h0 j)), ← form_sub, ← form_mul] at hpos
  have hX : Xᴴ = X := (form_hermitian (A i) F).eq
  refine ⟨X, hs.1, hs.2, ?_, ?_⟩
  · rw [hX]
    exact hpos
  · rw [hX]
    exact hpos

def LocalBound (ρ : (i : ℕ) → Y i → ℝ) : Prop :=
  ∀ i y (r : HaltingGroupWitness.Word (POneLetter (n + 1))),
    r ∈ (setup n (k a i) (f a i) (w i)).pOne →
    ∀ X : Test (Q a A s i y),
      localErr (a i).unitary (ratValue h.Cₚ₁) r X.val ≤ mass (Q a A s i y) * ρ i y

omit [∀ i, Nonempty (Y i)] in
theorem exists_uniform_slack (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0) :
    ∃ ρ : (i : ℕ) → Y i → ℝ, (∀ i y, 0 ≤ ρ i y) ∧
      Tendsto (fun i => ∑ y, mass (Q a A s i y) * ρ i y) l (𝓝 0) ∧ LocalBound a A s ρ := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  have hh (i : ℕ) := exists_local_slack (hk := (a i).hk)
    (a i).unitary (a i).passes.1 (pOne_checks n (k a i) (f a i) (w i))
    (pOne_nonempty n (k a i) (f a i) (w i)) (hp i)
    (fun y => mass_pos ((hp i).pos y).isHermitian ((hp i).idem y) (hn i y))
  choose ρ hρ hsum hlocal using hh
  have ht : Tendsto (fun i => 9 / (k a i : ℝ)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)).const_mul (9 : ℝ)
  refine ⟨ρ, hρ, ?_, hlocal⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => sum_nonneg fun y _ => mul_nonneg
      (mass_pos ((hp i).pos y).isHermitian ((hp i).idem y) (hn i y)).le (hρ i y)) hsum

variable (C : Component a l A s)
abbrev dim (i : ℕ) := rank (C.coords i)
abbrev V (i : ℕ) (t : Token n (f a) w (k a) i) := cornerUnitary (C.coords i) (C.polar i t)
abbrev Qc (i : ℕ) := Q a A s i (C.y i)
abbrev Fix (g : ElementaryGermAction.EL (n := Fin (n + 1 + 3)) l (S l (f a) w))
    (Z : RingQuotient (dim a l A s C) l) : Prop :=
  inner (embedUnits (dim a l A s C) l (C.action g)) Z = Z

omit [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] in
theorem fixedRoot_eq (t : POneLetter (n + 1)) :
    C.action (ElementaryGermAction.root l (S l (f a) w) (constantRoot n l (f a) w t.val)) =
      TracialUnitaryQuotient.q l (dim a l A s C)
        (fun i => V a l A s C i (fixedToken n (k a i) (f a i) (w i) t)) := by
  rw [C.action_exact]
  apply (TracialUnitaryQuotient.q_eq_iff l _ _ _).2
  have he : C.germRep (constantRoot n l (f a) w t.val).2 =ᶠ[l]
      (fun _ => coeff (FreeAlgebra.ι (ZMod 2)) t.val.2) :=
    Germ.coe_eq.mp (C.rep_exact (constantRoot n l (f a) w t.val).2)
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with i hi
  let T := fixedToken n (k a i) (f a i) (w i) t
  let g := ElementaryGermAction.generator l (S l (f a) w) C.germRep
    (constantRoot n l (f a) w t.val) i
  have hv : value (pValue (n + 1)) T.val = topEmbed (n + 1) g := by
    change value (pValue (n + 1)) (canonicalP (n + 1) [(t.val, false)]) = _
    rw [show value (pValue (n + 1)) (canonicalP (n + 1) [(t.val, false)]) =
      value (pValue (n + 1)) [(t.val, false)] from congrArg Subtype.val (canonicalP_spec _ _)]
    simp only [value_cons, value_nil, Bool.false_eq_true, ite_false, mul_one]
    change pValue (n + 1) t.val = topEmbed (n + 1)
      (transvectionUnit t.val.1.val.1 t.val.1.val.2 t.val.1.property
        (C.germRep (constantRoot n l (f a) w t.val).2 i))
    rw [hi, topEmbed_single]
    rfl
  change (0 : ℝ) = SlofstraSixRows.hsDistance
    (read n (f a) w (k a) (dim a l A s C) (V a l A s C) i g) (V a l A s C i T)
  rw [read_of_word n (f a) w (k a) (dim a l A s C) (V a l A s C) i g T hv,
    TracialUnitaryQuotient.distance_self]

variable (X : ∀ i, Test (Qc a l A s C i)) (Z : BSeq (dim a l A s C))
variable (hZ : ∀ i, Z.val i = coords (C.coords i) (X i).val)

omit [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] in
include hZ in
theorem polar_norm_eq (i : ℕ) (t : Token n (f a) w (k a) i) :
    norm₂ (dim a l A s C) i ((V a l A s C i t).val * Z.val i -
      Z.val i * (V a l A s C i t).val) =
    locNorm (Qc a l A s C i) (C.polar i t).val (X i).val := by
  rw [hZ]
  exact coords_comm_norm (C.coords i) (X i).val (X i).left (X i).right (C.polar i t)

omit [∀ i, Nonempty (Y i)] in
include hZ in
theorem raw_fixed_energy_tends (hp : ∀ i, Partition (Q a A s i))
    (hn : ∀ i y, Q a A s i y ≠ 0)
    (hfixed : ∀ t : POneLetter (n + 1),
      Fix a l A s C (ElementaryGermAction.root l (S l (f a) w) (constantRoot n l (f a) w t.val))
        (TracialMatrixQuotient.q (dim a l A s C) l Z)) :
    Tendsto (fun i => ∑ j, locNorm (Qc a l A s C i)
      (fixedMeasured (a i).unitary j).val (X i).val ^ 2) l (𝓝 0) := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  have HT (i : ℕ) : 0 < (Qc a l A s C i).trace.re := trace_pos _ i _ (hp i) (hn i (C.y i))
  have hg (t : POneLetter (n + 1)) : Tendsto (fun i => locNorm (Qc a l A s C i)
      (C.polar i (fixedToken n (k a i) (f a i) (w i) t)).val (X i).val) l (𝓝 0) := by
    have hx := hfixed t
    unfold Fix at hx
    rw [fixedRoot_eq] at hx
    exact ((exactAction_mk_fixed (dim a l A s C) l _ Z).mp hx).congr
      (fun i => polar_norm_eq a l A s C X Z hZ i _)
  suffices HH : ∀ j, Tendsto (fun i => locNorm (Qc a l A s C i)
      (fixedMeasured (a i).unitary j).val (X i).val) l (𝓝 0) by
    simpa only [zero_pow (by decide : 2 ≠ 0), sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ => (HH j).pow 2)
  intro j
  have hj : (pOneGenerators (n + 1)).get j ∈ pOneGenerators (n + 1) := List.get_mem ..
  obtain ⟨t, _, ht⟩ := List.mem_map.mp hj
  have he (i : ℕ) : fixedMeasured (a i).unitary j = (a i).unitary (pOneLabel (n + 1) t) := by
    simp only [fixedMeasured, ← ht, relabel, List.map_cons, List.map_nil,
      value_cons, value_nil, Bool.false_eq_true, ite_false, mul_one]
  have hbound := (hg t).add (C.err_tends.const_mul (2 : ℝ))
  simp only [mul_zero, add_zero] at hbound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun i => locNorm_nonneg _ _ _)
  intro i
  let τ := fixedToken n (k a i) (f a i) (w i) t
  have hb := polar_error_both ((hp i).pos _).isHermitian ((hp i).idem _) (HT i)
    (measured n (a i).unitary τ.val) (C.polar i τ) (X i) (C.err i) (C.polar_err i τ)
  have hb' := (abs_le.mp hb).2
  have hm : locNorm (Qc a l A s C i) (measured n (a i).unitary τ.val).val (X i).val =
      locNorm (Qc a l A s C i) (fixedMeasured (a i).unitary j).val (X i).val := by
    rcases fixedToken_measured n (k a i) (f a i) (w i) (a i).unitary t with h | h
    · rw [h, he]
    · rw [h, he, locNorm, locNorm, comm_star_norm]
  rw [hm] at hb'
  exact sub_le_iff_le_add'.mp hb'


omit [∀ i, Nonempty (Y i)] in
/-- A uniform bound for every available gate coefficient in the same
selected corner, with no dependence on the length of its P₁ word. -/
theorem local_root_displacement (hp : ∀ i, Partition (Q a A s i))
    (hn : ∀ i y, Q a A s i y ≠ 0) (ρ : (i : ℕ) → Y i → ℝ)
    (hρ : LocalBound a A s ρ)
    (i : ℕ) (ij : POIndices (n + 1)) (p : P) (ht : p ∈ B (f a i) (w i) (k a i)) :
    locNorm (Qc a l A s C i) (C.polar i (rootToken n (k a i) (a i).hk (f a i) (w i) ij p ht)).val
      (X i).val ≤
      Real.sqrt ((ratValue h.Cₚ₁ : ℝ) * (∑ j, locNorm (Qc a l A s C i)
        (fixedMeasured (a i).unitary j).val (X i).val ^ 2) + ρ i (C.y i)) + 2 * C.err i := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  let τ := rootToken n (k a i) (a i).hk (f a i) (w i) ij p ht
  let r := pOneWord n ij.val.property ij.property p
  have hr : r ∈ (setup n (k a i) (f a i) (w i)).pOne := pOne_member n _ ij ht
  have hpos : 0 < (Qc a l A s C i).trace.re := trace_pos _ i _ (hp i) (hn i (C.y i))
  have he := local_norm_bound (a i).unitary hpos (X i) (ratValue h.Cₚ₁) (ρ i (C.y i)) r
    (hρ i (C.y i) r hr (X i))
  have hb := polar_error_both ((hp i).pos _).isHermitian ((hp i).idem _) hpos
    (measured n (a i).unitary τ.val) (C.polar i τ) (X i) (C.err i) (C.polar_err i τ)
  have hleft := (abs_le.mp hb).1
  change -(2 * C.err i) ≤ locNorm (Qc a l A s C i) (oneMeasured (a i).unitary r).val
    (X i).val - locNorm (Qc a l A s C i) (C.polar i τ).val (X i).val at hleft
  have hright := Real.le_sqrt_of_sq_le he
  change locNorm (Qc a l A s C i) (C.polar i τ).val (X i).val ≤ _
  linarith only [hleft, hright]

omit [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)] in
theorem available_germ (hk : Tendsto (k a) l atTop) (r : S l (f a) w) :
    ∀ᶠ i in l, ∃ p ∈ B (f a i) (w i) (k a i),
      algebraEquiv.symm (ExecutableFreePolynomial.value p) = C.germRep r i := by
  obtain ⟨g, hg, hav⟩ := available_representatives (f a) w l (k a)
    (fun d => hk (eventually_ge_atTop d))
  have he : g r =ᶠ[l] C.germRep r := Germ.coe_eq.mp ((hg r).trans (C.rep_exact r).symm)
  filter_upwards [hav r, he] with i hi h
  exact h ▸ hi

omit [∀ i, Nonempty (Y i)] in
include hZ in
/-- Item (2) of the component lemma, stated at the finite test-center
representative and with the actual gate-germ elementary action. -/
theorem fixed_germ_column (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (hn : ∀ i y, Q a A s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : LocalBound a A s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (hfixed : ∀ t : POneLetter (n + 1),
      Fix a l A s C (ElementaryGermAction.root l (S l (f a) w) (constantRoot n l (f a) w t.val))
        (TracialMatrixQuotient.q (dim a l A s C) l Z))
    (r : R l (n + 1) (f a) w) (hr : r.1.val.2 ≠ 0) :
    Fix a l A s C (ElementaryGermAction.root l (S l (f a) w) r)
      (TracialMatrixQuotient.q (dim a l A s C) l Z) := by
  let d := dim a l A s C
  let un (i : ℕ) := read n (f a) w (k a) d (V a l A s C) i
    (ElementaryGermAction.generator l (S l (f a) w) C.germRep r i)
  let e (i : ℕ) := (ratValue h.Cₚ₁ : ℝ) * (∑ j,
    locNorm (Qc a l A s C i) (fixedMeasured (a i).unitary j).val (X i).val ^ 2) + ρ i (C.y i)
  have he₀ : Tendsto e l (𝓝 0) := by
    have hE := raw_fixed_energy_tends a l A s C X Z hZ hp hn hfixed
    simpa only [e, mul_zero, add_zero] using (hE.const_mul (ratValue h.Cₚ₁ : ℝ)).add hρ₀
  have hr₀ : Tendsto (fun i => Real.sqrt (e i) + 2 * C.err i) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using
      he₀.sqrt.add (C.err_tends.const_mul (2 : ℝ))
  unfold Fix
  rw [C.action_exact]
  apply (exactAction_mk_fixed d l un Z).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr₀
    (Eventually.of_forall fun i => norm₂_nonneg d i _) ?_
  filter_upwards [available_germ a l A s C hk r.2] with i hi
  obtain ⟨p, hmem, hval⟩ := hi
  let ij : POIndices (n + 1) := ⟨r.1, hr⟩
  let τ := rootToken n (k a i) (a i).hk (f a i) (w i) ij p hmem
  have hv := rootToken_value n (k a i) (a i).hk (f a i) (w i) ij p hmem
  rw [hval] at hv
  have hu : un i = V a l A s C i τ :=
    read_of_word n (f a) w (k a) d (V a l A s C) i _ τ hv
  rw [hu, polar_norm_eq a l A s C X Z hZ i τ]
  exact local_root_displacement a l A s C X hp hn ρ hρ i ij p hmem

end Papers.LowTotalDegree.BCSHalting.PrecisionColumnGerm
