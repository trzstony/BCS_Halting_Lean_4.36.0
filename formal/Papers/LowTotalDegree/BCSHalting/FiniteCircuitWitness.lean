module

public import Papers.LowTotalDegree.BCSHalting.FiniteCircuitGates
public import Papers.LowTotalDegree.BCSHalting.FiniteCodeClasses
public import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic

/-! The actual finite four-relator witness from uniform transfer of the
varying circuit's nodes. This theorem never replaces a varying gate by
a gate fixed independently of the precision or machine input. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteCircuitWitness

open Filter FiniteCircuitGates FiniteCodeClasses FourRelatorCompiler

variable {I : Type*}
local notation "Free" => FreeAlgebra (ZMod 2) Generator

/-- If every sequence of actual gate labels obeys its equation eventually,
then the concrete finite circuit has all its gate equations at once. -/
theorem eventual_all_actual_gates (l : Filter I) (T : I → Wang.TileSet)
    (R : I → Type) [∀ i, Ring (R i)] (φ : ∀ i, Free → R i)
    (h : ∀ e : ∀ i, {g : RingExpr Generator // g ∈ circuits (T i)},
      ∀ᶠ i in l, nodeLaw (FreeAlgebra.ι (ZMod 2)) (φ i) (e i).val) :
    ∀ᶠ i in l, ∀ e ∈ circuits (T i), nodeLaw (FreeAlgebra.ι (ZMod 2)) (φ i) e := by
  let _ (i : I) : Nonempty {g : RingExpr Generator // g ∈ circuits (T i)} :=
    ⟨⟨RingExpr.zero, by simp [circuits]⟩⟩
  have hh := eventually_all_of_sections
    (S := fun i => {g : RingExpr Generator // g ∈ circuits (T i)}) l
    (fun i e => nodeLaw (FreeAlgebra.ι (ZMod 2)) (φ i) e.val) h
  exact hh.mono fun i hi e he => hi ⟨e, he⟩

/-- Transfer the actual normalized gate lists to a finite target algebra.
The map on gate values is not assumed to be a ring homomorphism on
arbitrary source elements. The output is the finite-algebra witness
for the original four-relator compiler, and hence a periodic tiling. -/
theorem eventually_periodic_of_gate_laws (l : Filter I) (T : I → Wang.TileSet)
    (R : I → Type) [∀ i, Ring (R i)] [∀ i, Algebra (ZMod 2) (R i)] [∀ i, Finite (R i)]
    (φ : ∀ i, Free → R i)
    (hgates : ∀ᶠ i in l, ∀ e ∈ circuits (T i), nodeLaw (FreeAlgebra.ι (ZMod 2)) (φ i) e)
    (hzero : ∀ j : Fin 4, ∀ᶠ i in l, φ i (equations (T i) j).polynomial = 0)
    (hnonzero : ∀ᶠ i in l, φ i witness.polynomial ≠ 0) :
    ∀ᶠ i in l, Wang.HasDoublyPeriodicTiling (T i) := by
  have hzero' : ∀ᶠ i in l, ∀ j : Fin 4, φ i (equations (T i) j).polynomial = 0 :=
    eventually_all.mpr hzero
  filter_upwards [hgates, hzero', hnonzero] with i hg hz hn
  let _ : Nontrivial (R i) := ⟨⟨φ i witness.polynomial, 0, hn⟩⟩
  let _ : CharP (R i) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (R i)).injective 2
  let v := fun a => φ i (FreeAlgebra.ι (ZMod 2) a)
  obtain ⟨heq, hw⟩ := transfer_polynomials (T i) (φ i) hg
  refine (doubly_periodic_iff_finite_four_relator_model (T i)).mpr
    ⟨R i, inferInstance, inferInstance, inferInstance, FreeAlgebra.lift (ZMod 2) v, ?_, ?_⟩
  · rw [RelatorExpr.lift_polynomial]
    exact hn ∘ fun hh => hw.symm.trans hh
  · intro j
    rw [RelatorExpr.lift_polynomial]
    exact (heq j).trans (hz j)

end Papers.LowTotalDegree.BCSHalting.FiniteCircuitWitness
