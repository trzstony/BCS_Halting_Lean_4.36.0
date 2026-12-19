module

public import Papers.LowTotalDegree.BCSHalting.TracialRoundedSignAction
public import Papers.LowTotalDegree.BCSHalting.FiniteCodeCorrectionThreshold
public import Papers.LowTotalDegree.BCSHalting.FiniteModuleExtraction
import Mathlib.Tactic

/-! Assemble low-defect coordinate lists and rounded operators. The
limits of minimizing representatives are their exact corrected signs;
the finite operations may use a fallback, which is then uniformly absent. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialFiniteCodeLists

open Filter Topology Matrix CenterSignRounding TracialCenterInvariantL2
open TracialCenterHamming TracialCenterHammingMetric TracialFiniteSignLimit
open TracialRoundedSignAction FiniteCodeCorrectionThreshold
open FiniteCodeClasses FiniteClassModule FiniteGateActionLaws

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (C : Type) [AddCommGroup C] [Module (ZMod 2) C]

local notation "S" => Signs dim Ω Z

structure Spec where
  code : Multiplicative C →* S
  defect : ∀ i : ℕ, (J i → ZMod 2) → ℝ
  limitDefect : S → ℝ
  defect_nonneg : ∀ i a, 0 ≤ defect i a
  defect_zero : ∀ i, defect i 0 = 0
  defect_limit : ∀ a : ∀ i, J i → ZMod 2,
    Tendsto (fun i => defect i (a i)) Ω (𝓝 (limitDefect (point dim Ω Z a)))
  limitDefect_zero : ∀ c, limitDefect (code (Multiplicative.ofAdd c)) = 0
  sep : ∀ a b : C, a ≠ b → (1 / 2 : ℝ) - 1 / 10000 ≤
    hamming dim Ω Z (code (Multiplicative.ofAdd a)) (code (Multiplicative.ofAdd b))
  K : ℝ
  K_nonneg : 0 ≤ K
  correct : ∀ x : S, ∃ c : C, hamming dim Ω Z x (code (Multiplicative.ofAdd c)) ≤
    K * limitDefect x
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  cutoff_small : K * cutoff ≤ 1 / 100

namespace Spec

variable {dim Ω Z C} (D : Spec dim Ω Z C)
variable (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)

abbrev low (i : ℕ) := {a : J i → ZMod 2 // D.defect i a ≤ D.cutoff}
def low_zero (i : ℕ) : D.low i := ⟨0, by rw [D.defect_zero]; exact D.cutoff_pos.le⟩

instance (i : ℕ) : Nonempty (D.low i) := ⟨D.low_zero i⟩

instance (i : ℕ) : Finite (D.low i) :=
  inferInstanceAs (Finite {a : J i → ZMod 2 // D.defect i a ≤ D.cutoff})

def enter (i : ℕ) (a : J i → ZMod 2) : D.low i :=
  if ha : D.defect i a ≤ D.cutoff then ⟨a, ha⟩ else D.low_zero i

omit [Module (ZMod 2) C] in
theorem enter_never_fallback (a : ∀ i, J i → ZMod 2)
    (h : D.limitDefect (point dim Ω Z a) = 0) :
    ∀ᶠ i in (Ω : Filter ℕ), D.defect i (a i) ≤ D.cutoff := by
  exact ((h ▸ D.defect_limit a).eventually (Iio_mem_nhds D.cutoff_pos)).mono fun _ h => h.le

omit [Module (ZMod 2) C] in
theorem point_enter (a : ∀ i, J i → ZMod 2)
    (h : D.limitDefect (point dim Ω Z a) = 0) :
    point dim Ω Z (fun i => (D.enter i (a i)).val) = point dim Ω Z a := by
  have he : ∀ᶠ i in (Ω : Filter ℕ), (D.enter i (a i)).val = a i :=
    (D.enter_never_fallback a h).mono fun i hi => by rw [enter, dite_eq_left hi]
  apply Subtype.ext
  change TracialUnitaryQuotient.q (Ω : Filter ℕ) dim
      (TracialCenterSignModule.bitUnits dim Z (fun i => (D.enter i (a i)).val)) =
    TracialUnitaryQuotient.q (Ω : Filter ℕ) dim (TracialCenterSignModule.bitUnits dim Z a)
  apply (TracialUnitaryQuotient.q_eq_iff _ _ _ _).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with i hi
  have hEq : TracialCenterSignModule.bitUnits dim Z (fun i => (D.enter i (a i)).val) i =
      TracialCenterSignModule.bitUnits dim Z a i := by
    apply Subtype.ext
    rw [TracialCenterSignModule.bitUnits_apply, TracialCenterSignModule.bitUnits_apply, hi]
  rw [hEq, TracialUnitaryQuotient.distance_self]

def input : @Input ℕ (Ω : Filter ℕ) D.low C S (hammingMetric dim Ω Z hd).toPseudoMetricSpace := by
  let _ : MetricSpace S := hammingMetric dim Ω Z hd
  refine
    { point := fun a => point dim Ω Z (fun i => (a i).val)
      code := fun c => D.code (Multiplicative.ofAdd c)
      coordinateDist := fun i a b => finiteDist dim Z i a.val b.val
      coordinateDist_self := fun i a => finiteDist_self dim Z i a.val
      defect := fun i a => D.defect i a.val
      dist_limit := fun a b => finiteDist_limit dim Ω Z _ _
      close_to_code := ?_
      code_separated := D.sep
      lift_zero_defect := ?_ }
  · intro a
    let x := point dim Ω Z (fun i => (a i).val)
    have hTop : D.limitDefect x ≤ D.cutoff :=
      le_of_tendsto (D.defect_limit (fun i => (a i).val))
        (Eventually.of_forall fun i => (a i).property)
    obtain ⟨c, hc⟩ := D.correct x
    exact ⟨c, hc.trans ((mul_le_mul_of_nonneg_left hTop D.K_nonneg).trans D.cutoff_small)⟩
  · intro c
    obtain ⟨a, ha⟩ := point_surjective dim Ω Z (D.code (Multiplicative.ofAdd c))
    have hz := D.limitDefect_zero c
    have h := D.point_enter a (ha.symm ▸ hz)
    exact ⟨fun i => D.enter i (a i), h.trans ha,
      (show Tendsto (fun i => D.defect i (D.enter i (a i)).val) Ω (𝓝 0) by
        have hh := D.defect_limit (fun i => (D.enter i (a i)).val)
        rwa [h, ha, hz] at hh)⟩

def data : Data (Ω : Filter ℕ) D.low C := by
  let _ : MetricSpace S := hammingMetric dim Ω Z hd
  exact (D.input hd).toClassData

omit [Module (ZMod 2) C] in
theorem correct_of_exact (a : ∀ i, D.low i) (c : C)
    (h : point dim Ω Z (fun i => (a i).val) = D.code (Multiplicative.ofAdd c)) :
    (D.data hd).correct a = c := by
  let _ : MetricSpace S := hammingMetric dim Ω Z hd
  apply (D.input hd).unique_close a ((D.input hd).chosen_close a)
  change hamming dim Ω Z (point dim Ω Z (fun i => (a i).val))
    (D.code (Multiplicative.ofAdd c)) ≤ 1 / 100
  rw [h]
  change dist (D.code (Multiplicative.ofAdd c)) (D.code (Multiplicative.ofAdd c)) ≤ _
  rw [dist_self]
  norm_num

omit [Module (ZMod 2) C] in
theorem point_representative (a : ∀ i, (D.data hd).Class i) :
    point dim Ω Z (fun i => ((D.data hd).minRepresentative (a i)).val) =
      D.code (Multiplicative.ofAdd (read (D.data hd) a)) := by
  let _ : MetricSpace S := hammingMetric dim Ω Z hd
  let x i := ((D.data hd).minRepresentative (a i)).val
  have hLim := D.defect_limit x
  have hLo : 0 ≤ D.limitDefect (point dim Ω Z x) :=
    ge_of_tendsto hLim (Eventually.of_forall fun i => D.defect_nonneg i (x i))
  have hHi : D.limitDefect (point dim Ω Z x) ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    apply le_of_tendsto hLim
    exact ((D.data hd).defect_uniformly_vanishes hε).mono fun i hi => (hi (a i)).le
  obtain ⟨c, hc⟩ := D.correct (point dim Ω Z x)
  rw [le_antisymm hHi hLo, mul_zero] at hc
  have he : point dim Ω Z x = D.code (Multiplicative.ofAdd c) :=
    dist_eq_zero.mp (le_antisymm hc (hamming_nonneg dim Ω Z _ _))
  have hr : read (D.data hd) a = c :=
    D.correct_of_exact hd (fun i => (D.data hd).minRepresentative (a i)) c he
  rw [hr]
  exact he


omit [Module (ZMod 2) C] in
theorem read_of_raw (a : ∀ i, J i → ZMod 2) (c : C)
    (h : point dim Ω Z a = D.code (Multiplicative.ofAdd c)) :
    read (D.data hd) (fun i => ⟦D.enter i (a i)⟧) = c := by
  let b i := D.enter i (a i)
  have hz : D.limitDefect (point dim Ω Z a) = 0 := h ▸ D.limitDefect_zero c
  have he := (D.point_enter a hz).trans h
  have hc := D.correct_of_exact hd b c he
  have hEq := ((D.data hd).eventual_quotient_eq_iff_correct
    (fun i => (D.data hd).minRepresentative (⟦b i⟧ : (D.data hd).Class i)) b).mp
      (Eventually.of_forall fun i => (D.data hd).minRepresentative_class ⟦b i⟧)
  exact hEq.trans hc

def additiveTransfer : AddTransfer (D.data hd) where
  add i a b := ⟦D.enter i (((D.data hd).minRepresentative a).val +
    ((D.data hd).minRepresentative b).val)⟧
  zero i := ⟦D.enter i 0⟧
  read_add := by
    intro a b
    apply D.read_of_raw hd _ (read (D.data hd) a + read (D.data hd) b)
    change point dim Ω Z
      ((fun i => ((D.data hd).minRepresentative (a i)).val) +
        (fun i => ((D.data hd).minRepresentative (b i)).val)) = _
    rw [point_mul, D.point_representative hd a, D.point_representative hd b]
    exact (D.code.map_mul _ _).symm
  read_zero := by
    apply D.read_of_raw hd _ 0
    exact (point_zero dim Ω Z).trans D.code.map_one.symm

local notation "Free" => FreeAlgebra (ZMod 2) FourRelatorCompiler.Generator

structure RoundedGates (T : ℕ → Wang.TileSet) where
  op : ∀ i, Free → (J i → ZMod 2) → (J i → ZMod 2)
  limitOp : FiniteGateGerms.gateSubring (Ω : Filter ℕ)
    (fun i => FiniteCircuitGates.gateValues (T i)) →+* Module.End (ZMod 2) C
  point_op : ∀ (g : ∀ i, Gate (T i)) (a : ∀ i, J i → ZMod 2) (c : C),
    point dim Ω Z a = D.code (Multiplicative.ofAdd c) →
      point dim Ω Z (fun i => op i (g i).val (a i)) =
        D.code (Multiplicative.ofAdd (limitOp (gateGerm Ω T g) c))

def gateTransfer {T : ℕ → Wang.TileSet} (G : RoundedGates D T) : Transfer (D.data hd) T where
  op i g a := ⟦D.enter i (G.op i g ((D.data hd).minRepresentative a).val)⟧
  limitOp := G.limitOp
  read_op := by
    intro g a
    apply D.read_of_raw hd _ (G.limitOp (gateGerm Ω T g) (read (D.data hd) a))
    exact G.point_op g _ _ (D.point_representative hd a)

theorem gate_fallback_absent {T : ℕ → Wang.TileSet} (G : RoundedGates D T) :
    ∀ᶠ i in (Ω : Filter ℕ), ∀ (g : Gate (T i)) (a : (D.data hd).Class i),
      D.defect i (G.op i g.val ((D.data hd).minRepresentative a).val) ≤ D.cutoff := by
  let _ (i : ℕ) : Nonempty (Gate (T i)) := ⟨⟨0, zero_mem (T i)⟩⟩
  let _ (i : ℕ) : Nonempty ((D.data hd).Class i) := ⟨⟦D.low_zero i⟧⟩
  have h : ∀ᶠ i in (Ω : Filter ℕ),
      ∀ p : Gate (T i) × (D.data hd).Class i, D.defect i
        (G.op i p.1.val ((D.data hd).minRepresentative p.2).val) ≤ D.cutoff := by
    apply eventually_all_of_sections
    intro p
    let g i := (p i).1
    let a i := (p i).2
    have hPt := G.point_op g _ _ (D.point_representative hd a)
    exact D.enter_never_fallback _ (hPt ▸ D.limitDefect_zero _)
  exact h.mono fun i hi g a => hi (g, a)

include hd in
theorem eventually_periodic {T : ℕ → Wang.TileSet} (G : RoundedGates D T)
    (hKill : ∀ j, G.limitOp (gateGerm Ω T (FiniteModuleExtraction.equationGate T j)) = 0)
    (hDetect : G.limitOp (gateGerm Ω T (FiniteModuleExtraction.witnessGate T)) ≠ 0) :
    ∀ᶠ i in (Ω : Filter ℕ), Wang.HasDoublyPeriodicTiling (T i) :=
  FiniteModuleExtraction.eventually_periodic_of_limit (D.data hd) T
    (D.additiveTransfer hd) (D.gateTransfer hd G) hKill hDetect

end Spec
end Papers.LowTotalDegree.BCSHalting.TracialFiniteCodeLists
