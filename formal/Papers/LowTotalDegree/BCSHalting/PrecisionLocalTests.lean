module
public import Papers.LowTotalDegree.BCSHalting.PrecisionCompilerGermAction
public import Papers.LowTotalDegree.BCSHalting.BaseCertifiedObstruction
import Mathlib.Tactic

/-! The tested multiplication words in the exact precision compiler yield
the local operation interface on its actual matrix carrier. The unit law
is a consequence of the tested triple for the identity itself. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionLocalTests
open Filter Matrix MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open PrecisionCompilerGermAction PrecisionCircuitAction PrecisionFiniteCompiler
open PrecisionTransvectionLists PrecisionCanonicalWords MatrixRationalSOSSearch
open MatrixSOSKazhdanInputs ExecutableTrueIdentities
open HaltingGroupWitness (Word value wordInverse)
open FourRelatorCompiler (Generator)
open SlofstraSixRows BaseRestrictionGap BaseNormalClosureCertificate
open scoped Topology Matrix.Norms.Frobenius

variable {ι : Type} (n : ℕ)
variable (f : ι → Fin 4 → RelatorExpr Generator) (w : ι → RelatorExpr Generator)
variable (k : ι → ℕ)

theorem canonical_eq_of_value {u v : Word (PLetter n)}
    (h : value (pValue n) u = value (pValue n) v) :
    canonicalP n u = canonicalP n v := by
  apply name_eq
  have hp : letter n (pLabel n) = pValue n := rfl
  simpa only [actual, value_relabel, hp] using h

theorem canonical_of_mem_top (i : ι) {u : Word (PLetter (n + 1))}
    (hu : u ∈ (setup n (k i) (f i) (w i)).top) :
    canonicalP (n + 1) u = u := by
  change u ∈ selected _ _ _ _ at hu
  unfold selected at hu
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
  apply canonical_eq_of_value
  exact congrArg Subtype.val (canonicalP_spec _ _)

theorem unique_top (i : ι) {u v : Word (PLetter (n + 1))}
    (hu : u ∈ (setup n (k i) (f i) (w i)).top)
    (hv : v ∈ (setup n (k i) (f i) (w i)).top)
    (he : value (pValue (n + 1)) u = value (pValue (n + 1)) v) : u = v := by
  rw [← canonical_of_mem_top n f w k i hu, ← canonical_of_mem_top n f w k i hv]
  exact canonical_eq_of_value _ he

def selectedName (i : ι) (x : UnitsTop (n + 1)) : Word (PLetter (n + 1)) := by
  classical
  exact if h : x ∈ testCarrier n f w k i then h.choose else []

theorem selectedName_spec (i : ι) {x : UnitsTop (n + 1)} (hx : x ∈ testCarrier n f w k i) :
    selectedName n f w k i x ∈ (setup n (k i) (f i) (w i)).top ∧
      value (pValue (n + 1)) (selectedName n f w k i x) = topEmbed (n + 1) x := by
  rw [selectedName, dite_eq_left hx]
  exact hx.choose_spec

theorem selectedName_eq (i : ι) {x : UnitsTop (n + 1)} {u : Word (PLetter (n + 1))}
    (hu : u ∈ (setup n (k i) (f i) (w i)).top)
    (he : value (pValue (n + 1)) u = topEmbed (n + 1) x) :
    selectedName n f w k i x = u := by
  have hx : x ∈ testCarrier n f w k i := ⟨u, hu, he⟩
  obtain ⟨hs, hval⟩ := selectedName_spec n f w k i hx
  exact unique_top n f w k i hs hu (hval.trans he.symm)

theorem relator_mem (i : ι) (u v t : Word (PLetter (n + 1)))
    (hu : u ∈ (setup n (k i) (f i) (w i)).top)
    (hv : v ∈ (setup n (k i) (f i) (w i)).top)
    (ht : t ∈ (setup n (k i) (f i) (w i)).top)
    (he : value (pValue (n + 1)) u * value (pValue (n + 1)) v =
      value (pValue (n + 1)) t) :
    relabel (pLabel (n + 1)) (u ++ v ++ wordInverse t) ∈
      (setup n (k i) (f i) (w i)).directChecks := by
  let L := (setup n (k i) (f i) (w i)).top
  have htr : (u, v, t) ∈ multiplicationTriples (n + 1) L := by
    exact (multiplicationTriples_spec _ _ _ _ _).mpr
      ⟨hu, hv, ht, Subtype.ext he⟩
  have hc : relabel (pLabel (n + 1)) (u ++ v ++ wordInverse t) ∈
      multiplicationTests (n + 1) L := List.mem_map.mpr ⟨(u, v, t), htr, rfl⟩
  simp only [setup, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr hc)))

variable (ω : Filter ι) (dim : ι → ℕ)
variable (V : (i : ι) → Word (PLetter (n + 1)) → U (Fin (dim i)))
variable (e : ι → ℝ)

theorem mul_bound
    (hrel : ∀ i (u v t : Word (PLetter (n + 1))),
      relabel (pLabel (n + 1)) (u ++ v ++ wordInverse t) ∈
        (setup n (k i) (f i) (w i)).directChecks →
      hsDistance (V i u * V i v * (V i t)⁻¹) 1 ≤ e i)
    (i : ι) (x y : UnitsTop (n + 1))
    (hx : x ∈ testCarrier n f w k i) (hy : y ∈ testCarrier n f w k i)
    (hxy : x * y ∈ testCarrier n f w k i) :
    hsDistance (V i (selectedName n f w k i (x * y)))
      (V i (selectedName n f w k i x) * V i (selectedName n f w k i y)) ≤ e i := by
  obtain ⟨hu, huval⟩ := selectedName_spec n f w k i hx
  obtain ⟨hv, hvval⟩ := selectedName_spec n f w k i hy
  obtain ⟨ht, htval⟩ := selectedName_spec n f w k i hxy
  have hh := hrel i _ _ _ (relator_mem n f w k i _ _ _ hu hv ht
    (by rw [huval, hvval, htval, map_mul]))
  rw [hs_mul_inv_one] at hh
  simpa only [hsDistance, norm_sub_rev] using hh

def localTests (he : Tendsto e ω (𝓝 0))
    (hrel : ∀ i (u v t : Word (PLetter (n + 1))),
      relabel (pLabel (n + 1)) (u ++ v ++ wordInverse t) ∈
        (setup n (k i) (f i) (w i)).directChecks →
      hsDistance (V i u * V i v * (V i t)⁻¹) 1 ≤ e i) :
    GrowingLocalAction.Tests (G := UnitsTop (n + 1)) ω dim where
  available := testCarrier n f w k
  value i x := V i (selectedName n f w k i x)
  err := e
  tends := he
  mul := mul_bound n f w k dim V e hrel
  one := by
    intro i hi
    obtain ⟨hu, hval⟩ := selectedName_spec n f w k i hi
    have hb := hrel i _ _ _ (relator_mem n f w k i _ _ _ hu hu hu
      (by rw [hval, map_one, mul_one]))
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hb

end Papers.LowTotalDegree.BCSHalting.PrecisionLocalTests
