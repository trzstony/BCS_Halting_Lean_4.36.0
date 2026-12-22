module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHRootConjugation
public import Papers.LowTotalDegree.BCSHalting.PrecisionGermCharacteristic
public import Papers.LowTotalDegree.BCSHalting.LocalCenterNormalizer
import Mathlib.Tactic

/-! Exact selected-quotient normalization. The representative interface
allows a bounded local commutant element to be scaled to supported
corner contractions before applying the uniform locH inequality. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHNormalization

open Turing Filter Matrix MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills PrecisionTableAction
open PrecisionKilledComponent PrecisionColumnLocal PrecisionCircuitAction PrecisionGermGates
open PrecisionHSelected PrecisionHRootConjugation PrecisionGermCharacteristic
open UniformWordProjections CenterSignRounding CornerCoordinateMatrix CornerWordTransport
open FiniteMatrixSpecialization LocalCenterNormalizer TracialMatrixQuotient TracialQuotientAction
open PrimitiveGaussianCodes (ratValue)
open scoped Topology BigOperators Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a l A s)
variable (H : ∀ i, HGen n → CornerUnitary (cut a l A s C i))

abbrev CornerRing := RingQuotient (dims a l A s C) l

abbrev action := exactAction (dims a l A s C) l C.action

def commutant : Subring (CornerRing a l A s C) :=
  Subring.centralizer (Set.range (Himage a l A s C H))

/-- It suffices to represent each element by a supported contraction
test up to central scalar multiplication. In the usual application the
scalar is a uniform norm bound, so dividing by it keeps commutation. -/
def HasTestRepresentatives : Prop :=
  ∀ x ∈ commutant a l A s C H,
    ∃ (c : CornerRing a l A s C) (X : ∀ i, Test (cut a l A s C i))
      (Z : BSeq (dims a l A s C)),
      (∀ y, Commute y c) ∧ x = c * q _ l Z ∧
      (∀ i, Z.val i = coords (C.coords i) (X i).val) ∧
      (∀ j, Commute (Himage a l A s C H j) (q _ l Z))

abbrev LocalEstimate (η : ℕ → ℝ) :=
  ∀ i (g : Token n (f a) w (k a) i) (j : HGen n) (X : Test (cut a l A s C i)),
    locNorm (cut a l A s C i) ((C.polar i g).val * (H i j).val * (C.polar i g).valᴴ) X.val ^ 2 ≤
      (ratValue h.Cₕ : ℝ) *
        (∑ t, locNorm (cut a l A s C i) (H i t).val X.val ^ 2) + η i

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (Y i)] in
theorem root_inv [NeBot l] (r : Root a l) :
    (ElementaryGermAction.root l (S l (f a) w) r)⁻¹ =
      ElementaryGermAction.root l (S l (f a) w) r := by
  have : CharP (S l (f a) w) 2 := subring_charP l _
  symm
  apply eq_inv_of_mul_eq_one_right
  apply Subtype.ext
  exact transvectionUnit_involutory r.1.property (CharTwo.add_self_eq_zero r.2)

set_option maxHeartbeats 1000000 in
-- The local estimate is applied only to the exact supported test representative.
theorem root_preserves [NeBot l] (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0))
    (hLoc : LocalEstimate a l A s C H η) (hRep : HasTestRepresentatives a l A s C H)
    (r : Root a l) :
    Set.MapsTo (action a l A s C (ElementaryGermAction.root l (S l (f a) w) r))
      (commutant a l A s C H) (commutant a l A s C H) := by
  let r₀ := ElementaryGermAction.root l (S l (f a) w) r
  let F := action a l A s C r₀
  intro x hx
  obtain ⟨c, X, Z, hc, he, hZ, hcomm⟩ := hRep x hx
  have hInv : (F : RingAut (CornerRing a l A s C))⁻¹ = F := by
    change (action a l A s C r₀)⁻¹ = action a l A s C r₀
    rw [← map_inv, root_inv a l r]
  have hf (j : HGen n) : Commute (F.symm (Himage a l A s C H j)) (q _ l Z) := by
    change Commute ((F : RingAut (CornerRing a l A s C))⁻¹ (Himage a l A s C H j)) (q _ l Z)
    rw [hInv]
    exact root_conjugate_commutes a l A s C H hk hp η hη hLoc r j X Z hZ hcomm
  have hz : F (q _ l Z) ∈ commutant a l A s C H := maps_commutant _ F _ hf
  have hcc : F c ∈ commutant a l A s C H := by
    change F c ∈ Subring.centralizer (Set.range (Himage a l A s C H))
    apply (Subring.mem_centralizer_iff).2
    rintro _ ⟨j, rfl⟩
    have hh := congrArg F (hc (F.symm (Himage a l A s C H j))).eq
    simpa only [F.map_mul, RingEquiv.apply_symm_apply] using hh
  change F x ∈ commutant a l A s C H
  rw [he, F.map_mul]
  exact (commutant a l A s C H).mul_mem hcc hz

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (Y i)] in
theorem subgroup_eq_top_of_roots
    (D : Subgroup (ElementaryGermAction.EL (n := Fin (n + 1 + 3)) l (S l (f a) w)))
    (hD : ∀ r : Root a l, ElementaryGermAction.root l (S l (f a) w) r ∈ D) :
    D = ⊤ := by
  let E := ElementaryMatrixGerms.elementaryGroup (Fin (n + 1 + 3)) (S l (f a) w)
  have he : E ≤ D.map E.subtype := by
    unfold E ElementaryMatrixGerms.elementaryGroup
    apply (Subgroup.closure_le (D.map E.subtype)).2
    rintro _ ⟨i, j, hij, c, rfl⟩
    exact Subgroup.mem_map.mpr
      ⟨ElementaryGermAction.root l (S l (f a) w) (⟨(i, j), hij⟩, c), hD _, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, ey⟩ := Subgroup.mem_map.mp (he x.property)
  exact E.subtype_injective ey ▸ hy

theorem action_normalizes [NeBot l] (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A s i)) (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0))
    (hLoc : LocalEstimate a l A s C H η) (hRep : HasTestRepresentatives a l A s C H) :
    ∀ g, Set.MapsTo (action a l A s C g) (commutant a l A s C H) (commutant a l A s C H) := by
  let F := action a l A s C
  let S₀ := commutant a l A s C H
  let G := ElementaryGermAction.EL (n := Fin (n + 1 + 3)) l (S l (f a) w)
  let D : Subgroup G := {
    carrier := {g | Set.MapsTo (F g) S₀ S₀ ∧ Set.MapsTo (F g⁻¹) S₀ S₀}
    one_mem' := by
      change Set.MapsTo (F 1) S₀ S₀ ∧ Set.MapsTo (F ((1 : G)⁻¹)) S₀ S₀
      rw [inv_one, map_one]
      exact ⟨fun _ hx => hx, fun _ hx => hx⟩
    mul_mem' := by
      intro g k hg hk
      change Set.MapsTo (F g) S₀ S₀ ∧ Set.MapsTo (F g⁻¹) S₀ S₀ at hg
      change Set.MapsTo (F k) S₀ S₀ ∧ Set.MapsTo (F k⁻¹) S₀ S₀ at hk
      change Set.MapsTo (F (g * k)) S₀ S₀ ∧ Set.MapsTo (F (g * k)⁻¹) S₀ S₀
      rw [_root_.mul_inv_rev, F.map_mul, F.map_mul]
      exact ⟨fun _ hx => hg.1 (hk.1 hx), fun _ hx => hk.2 (hg.2 hx)⟩
    inv_mem' := by
      intro g hg
      obtain ⟨h₁, h₂⟩ := hg
      change Set.MapsTo (F g⁻¹) S₀ S₀ ∧ Set.MapsTo (F (g⁻¹)⁻¹) S₀ S₀
      rw [inv_inv]
      exact ⟨h₂, h₁⟩ }
  have hd : D = ⊤ := subgroup_eq_top_of_roots a l D (fun r => by
    have hr := root_preserves a l A s C H hk hp η hη hLoc hRep r
    change Set.MapsTo (F (ElementaryGermAction.root l (S l (f a) w) r)) S₀ S₀ ∧
      Set.MapsTo (F (ElementaryGermAction.root l (S l (f a) w) r)⁻¹) S₀ S₀
    rw [root_inv a l r]
    exact ⟨hr, hr⟩)
  intro g
  have hg : g ∈ D := hd.symm ▸ Subgroup.mem_top g
  exact hg.1

end Papers.LowTotalDegree.BCSHalting.PrecisionHNormalization
