module

public import Papers.LowTotalDegree.BCSHalting.BinarySpanTransport
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! The actual invertible binary matrices act transitively on ordered
independent frames. A matrix fixing the first vector transports any
second independent vector to any other. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinaryFrameTransitivity

open Matrix BinaryAdaptedCoordinates BinarySpanTransport

variable {I K : Type} [Fintype I] [DecidableEq I] [Finite K]

theorem frame_transitive (f g : K → Columns (I := I))
    (hf : LinearIndependent (ZMod 2) f) (hg : LinearIndependent (ZMod 2) g) :
    ∃ M : (Matrix I I (ZMod 2))ˣ, ∀ i, linearOfUnit M (f i) = g i := by
  classical
  let hF := hf.linearIndepOn_id
  let hG := hg.linearIndepOn_id
  let bF := Module.Basis.extend hF
  let bG := Module.Basis.extend hG
  let eF := bF.indexEquiv (Pi.basisFun (ZMod 2) I)
  let eG := bG.indexEquiv (Pi.basisFun (ZMod 2) I)
  let jF (i : K) : hF.extend (Set.subset_univ _) :=
    ⟨f i, Module.Basis.subset_extend hF (Set.mem_range_self i)⟩
  let jG (i : K) : hG.extend (Set.subset_univ _) :=
    ⟨g i, Module.Basis.subset_extend hG (Set.mem_range_self i)⟩
  have hjF : Function.Injective jF := fun _ _ h => hf.injective (congrArg Subtype.val h)
  have hjG : Function.Injective jG := fun _ _ h => hg.injective (congrArg Subtype.val h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (eF ∘ jF) (eG ∘ jG)
    (eF.injective.comp hjF) (eG.injective.comp hjG)
  let e := eF.trans (σ.trans eG.symm)
  let L := bF.equiv bG e
  let M : (Matrix I I (ZMod 2))ˣ := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv L)
  have hM : linearOfUnit M = L := by
    unfold linearOfUnit M
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨M, fun i => ?_⟩
  have hIdx : e (jF i) = jG i := by
    change eG.symm (σ (eF (jF i))) = jG i
    have hs : σ (eF (jF i)) = eG (jG i) := hσ i
    rw [hs, eG.symm_apply_apply]
  rw [hM, ← show bF (jF i) = f i from Module.Basis.extend_apply_self hF (jF i)]
  rw [show L (bF (jF i)) = bG (e (jF i)) from Module.Basis.equiv_apply _ _ _ _,
    hIdx, Module.Basis.extend_apply_self]

omit [Finite K] in
theorem fixes_first_frame_transitive {a v w : Columns (I := I)}
    (hv : LinearIndependent (ZMod 2) ![a, v]) (hw : LinearIndependent (ZMod 2) ![a, w]) :
    ∃ M : (Matrix I I (ZMod 2))ˣ, linearOfUnit M a = a ∧ linearOfUnit M v = w := by
  obtain ⟨M, hM⟩ := frame_transitive ![a, v] ![a, w] hv hw
  exact ⟨M, hM 0, hM 1⟩

omit [Fintype I] [DecidableEq I] [Finite K] in
theorem independent_pair_of_distinct {a b : Columns (I := I)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    LinearIndependent (ZMod 2) ![a, b] := by
  apply linearIndependent_fin2.mpr
  refine ⟨hb, ?_⟩
  intro c
  change c • b ≠ a
  have hc : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with rfl | rfl
  · simpa only [zero_smul] using ha.symm
  · simpa only [one_smul] using hab.symm

omit [Finite K] in
theorem fixes_first_nonzero_transitive {a v w : Columns (I := I)}
    (ha : a ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hav : a ≠ v) (haw : a ≠ w) :
    ∃ M : (Matrix I I (ZMod 2))ˣ, linearOfUnit M a = a ∧ linearOfUnit M v = w :=
  fixes_first_frame_transitive (independent_pair_of_distinct ha hv hav)
    (independent_pair_of_distinct ha hw haw)

omit [Finite K] in
theorem nonzero_transitive {a b : Columns (I := I)} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ M : (Matrix I I (ZMod 2))ˣ, linearOfUnit M a = b := by
  have hA : LinearIndependent (ZMod 2) (fun _ : Unit => a) := linearIndependent_unique_iff.mpr ha
  have hB : LinearIndependent (ZMod 2) (fun _ : Unit => b) := linearIndependent_unique_iff.mpr hb
  obtain ⟨M, hM⟩ := frame_transitive (fun _ : Unit => a) (fun _ : Unit => b) hA hB
  exact ⟨M, hM ()⟩


end Papers.LowTotalDegree.BCSHalting.BinaryFrameTransitivity
