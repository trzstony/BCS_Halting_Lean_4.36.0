module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelFieldChoice
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewCompose
import Mathlib.Tactic

/-! The second, independent kernel-code tester for each ordered first-layer
view. Its input slots are wired to the actual first-layer positions; this
can identify multiple slots with one bit name without changing their law. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler.Chosen

open CVY HaltingLCSCodeView

abbrev Tests (n : ℕ) :=
  Query (Field n) (Pt (Field n) (gridDimension n + gridDimension n))
    (gridDimension n + gridDimension n + 1) n

abbrev Names (n : ℕ) :=
  Name (Field n) (Field n) n (gridDimension n + gridDimension n + 1)

def views {n : ℕ} (C : Submodule Bit (Word n)) :
    Views (Fintype.card (Names n)) (Tests n) := (concrete C).viewData.views

def draws {n : ℕ} (μ : PMF (Fin n)) : PMF (Tests n) := law (by omega) μ

abbrev Aux (n : ℕ) :=
  Pt (Field n) (gridDimension n + gridDimension n + 1) × Field n

variable {n : ℕ} (C : Submodule Bit (Word n))

abbrev AllNames := Fin (Fintype.card (Names n)) ⊕ (Σ r : Tests n, Aux ((views C).width r))

def outerName (i : Fin (Fintype.card (Names n))) :
    Fin (Fintype.card (AllNames C)) := Fintype.equivFin _ (.inl i)

def innerName (r : Tests n) (i : Fin (Fintype.card (Names ((views C).width r)))) :
    Fin (Fintype.card (AllNames C)) :=
  Fintype.equivFin _ (match (Fintype.equivFin (Names ((views C).width r))).symm i with
    | .inl j => .inl ((views C).index r j)
    | .inr a => .inr ⟨r, a⟩)

def shortViews : Views (Fintype.card (AllNames C))
    (Σ r : Tests n, Tests ((views C).width r)) :=
  flatViews (fun r => views ((views C).legal r)) (innerName C)

def shortInput : Fin n → Fin (Fintype.card (AllNames C)) :=
  outerName C ∘ (concrete C).viewData.inputNames

def shortDraws (μ : PMF (Fin n)) : PMF (Σ r : Tests n, Tests ((views C).width r)) :=
  flatLaw (draws μ) (fun r => draws (viewUniform (views C) r))

theorem innerName_input (r : Tests n) (j : Fin ((views C).width r)) :
    innerName C r ((concrete ((views C).legal r)).viewData.inputNames j) =
      outerName C ((views C).index r j) := by
  simp [innerName, ViewData.inputNames, outerName]

theorem concreteConstant_nonneg : 0 ≤ concreteConstant := by
  unfold concreteConstant
  positivity

theorem shortRobust (μ : PMF (Fin n)) :
    Robust (shortViews C) (shortDraws C μ) C μ (shortInput C)
      (concreteConstant * concreteConstant) := by
  refine robust_flatViews (views C) (fun r => views ((views C).legal r))
    (draws μ) (fun r => draws (viewUniform (views C) r)) C μ
    (concrete C).viewData.inputNames (outerName C) (innerName C)
    (fun r => (concrete ((views C).legal r)).viewData.inputNames)
    (innerName_input C) concreteConstant_nonneg (concrete_correct C μ).1 ?_
  intro r
  exact (concrete_correct ((views C).legal r) (viewUniform (views C) r)).1

def viewRead (r : Tests n) : Word (Fintype.card (Names n)) →ₗ[Bit] Word ((views C).width r) :=
  LinearMap.pi fun j => LinearMap.proj ((views C).index r j)

def shortHonest : Word n →ₗ[Bit] Word (Fintype.card (AllNames C)) :=
  LinearMap.pi fun i =>
    match (Fintype.equivFin (AllNames C)).symm i with
    | .inl b => (LinearMap.proj b).comp (concrete C).honestTable
    | .inr ⟨r, a⟩ =>
      (LinearMap.proj ((Fintype.equivFin (Names ((views C).width r))) (.inr a))).comp
        ((concrete ((views C).legal r)).honestTable.comp
          ((viewRead C r).comp (concrete C).honestTable))

theorem shortHonest_input (x : Word n) (i : Fin n) :
    shortHonest C x (shortInput C i) = x i := by
  change shortHonest C x (outerName C ((concrete C).viewData.inputNames i)) = x i
  have hv := honestTable_input (concrete C) x i
  change (concrete C).honestTable x ((concrete C).viewData.inputNames i) = x i at hv
  simpa [shortHonest, outerName] using hv

theorem shortHonest_inner (x : Word n) (r : Tests n) :
    shortHonest C x ∘ innerName C r =
    (concrete ((views C).legal r)).honestTable
      (restrict (views C) r ((concrete C).honestTable x)) := by
  funext i
  let e := Fintype.equivFin (Names ((views C).width r))
  have hi := e.apply_symm_apply i
  rcases h : e.symm i with j | a
  · rw [← hi, h]
    have hv := honestTable_input (concrete ((views C).legal r))
      (restrict (views C) r ((concrete C).honestTable x)) j
    change (concrete ((views C).legal r)).honestTable _ (e (.inl j)) = _ at hv
    simp [Function.comp_apply, shortHonest, innerName, e]
    exact hv.symm
  · rw [← hi, h]
    simp [Function.comp_apply, shortHonest, innerName, e]
    rfl

theorem shortHonest_legal (μ : PMF (Fin n)) (x : Word n) (hx : x ∈ C)
    (q : Σ r : Tests n, Tests ((views C).width r)) :
    restrict (shortViews C) q (shortHonest C x) ∈ (shortViews C).legal q := by
  change restrict (views ((views C).legal q.1)) q.2
    (shortHonest C x ∘ innerName C q.1) ∈ (views ((views C).legal q.1)).legal q.2
  rw [shortHonest_inner]
  exact (concrete_correct ((views C).legal q.1) (viewUniform (views C) q.1)).2 _ 
    ((concrete_correct C μ).2 x hx q.1) q.2

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler.Chosen
