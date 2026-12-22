module

public import Papers.LowTotalDegree.BCSHalting.EJDiagonalKazhdan
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineKazhdan
public import Papers.LowTotalDegree.BCSHalting.MatrixSOSKazhdanInputs
import Mathlib.Tactic

/-! Exact uniform displacement for the two actual machine alphabets P and H,
obtained by pulling back the unitary action to the audited elementary groups. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJMachineDisplacement

open MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups MatrixMachineKazhdan
open MatrixBlockSubgroups MatrixBlockDecomposition MatrixBlockFactorEntries
open MatrixBlockDisplacement MatrixBlockKazhdanConstants MatrixBlockTransport
open MatrixSOSKazhdanInputs MatrixRationalSOSSearch GroupDisplacement
open EJDiagonalAssembly EJKazhdanScalars EJDiagonalKazhdan FiniteMatrixSpecialization
open CorrectedCodeMatrixAction (root)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def pFromElementary (n : ℕ) : elementary (Fin (n + 3)) A →* group n (pLabel n) :=
  ((topEmbed n).comp (elementary (Fin (n + 3)) A).subtype).codRestrict _
    (fun g => by
      rw [p_group, pGenerated_eq]
      exact ⟨g.val, g.property, rfl⟩)

theorem pFromElementary_surjective (n : ℕ) : Function.Surjective (pFromElementary n) := by
  intro g
  have hg := g.property
  change g.val ∈ pGenerated n at hg
  rw [pGenerated_eq] at hg
  obtain ⟨a, ha, he⟩ := hg
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

theorem p_sigma (n : ℕ) (s : SigmaIndex (Fin (n + 3))) :
    pFromElementary n (sigma s) = denote n (pLabel n) [(s, false)] := by
  apply Subtype.ext
  change topEmbed n (transvectionUnit s.1.val.1 s.1.val.2 s.1.property
    (coeff (FreeAlgebra.ι (ZMod 2)) s.2)) = _
  rw [topEmbed_single]
  change _ = pValue n s * 1
  rw [mul_one]
  rfl

theorem p_uniform (n : ℕ) (π : group n (pLabel n) →* K ≃ₗᵢ[ℂ] K)
    (v : K) (δ : ℝ) (hGen : ∀ s : PLetter n, ‖π (denote n (pLabel n) [(s, false)]) v - v‖ ≤ δ)
    (g : group n (pLabel n)) :
    ‖π g v - v‖ ≤ (2 / diagonalConstant (n + 3)) * δ := by
  obtain ⟨a, rfl⟩ := pFromElementary_surjective n g
  have hh := all_elements_complex (I := Fin (n + 3)) (by simp)
    (π.comp (pFromElementary n)) v δ (fun s => by
      change ‖π (pFromElementary n (sigma s)) v - v‖ ≤ δ
      rw [p_sigma]
      exact hGen s) a
  rw [Fintype.card_fin] at hh
  exact hh

def middleInSplit (n : ℕ) : elementary (Fin 4) A →* hSplit n :=
  (((rightDiag (Fin (n + 3))).comp (leftDiag Unit)).comp
    (elementary (Fin 4) A).subtype).codRestrict _ (fun g => by
      apply (mem_hSubgroup _ _).2
      refine ⟨g.val, g.property, 0, 0, 0, ?_⟩
      change rightDiag _ (leftDiag Unit _) = hBlock _ 0 0 0
      simp [hBlock, upperRight_zero])

theorem hEquiv_val (n : ℕ) (g : hSplit n) : (hEquiv n g).val = inMachine n g.val := rfl

theorem h_sigma (n : ℕ) (s : SigmaIndex (Fin 4)) :
    hEquiv n (middleInSplit n (sigma s)) = denote n (hLabel n) [(.inl s, false)] := by
  apply Subtype.ext
  rw [hEquiv_val]
  change inMachine n (rightDiag _ (leftDiag Unit (transvectionUnit s.1.val.1 s.1.val.2
    s.1.property (coeff (FreeAlgebra.ι (ZMod 2)) s.2)))) = _
  rw [← midSingle_eq_diagonal, inMachine_mid]
  change _ = hValue n (.inl s) * 1
  rw [mul_one]
  rfl

theorem h_generator_b (n : ℕ) (i : Fin (n + 3)) (j : Fin 4) :
    hEquiv n ⟨bSingle Unit i j 1, b_in_hSplit n i j 1⟩ =
      denote n (hLabel n) [(.inr (.inl (i, j)), false)] := by
  apply Subtype.ext
  rw [hEquiv_val]
  change inMachine n (bSingle Unit i j 1) = hValue n (.inr (.inl (i, j))) * 1
  rw [inMachine_b, mul_one]
  rfl

theorem h_generator_v (n : ℕ) (j : Fin 4) :
    hEquiv n ⟨vSingle (Fin (n + 3)) j () 1, v_in_hSplit n j 1⟩ =
      denote n (hLabel n) [(.inr (.inr j), false)] := by
  apply Subtype.ext
  rw [hEquiv_val]
  change inMachine n (vSingle (Fin (n + 3)) j () 1) = hValue n (.inr (.inr j)) * 1
  rw [inMachine_v, mul_one]
  rfl

theorem h_uniform (n : ℕ) (π : group n (hLabel n) →* K ≃ₗᵢ[ℂ] K)
    (v : K) (δ : ℝ) (hGen : ∀ s : HLetter n, ‖π (denote n (hLabel n) [(s, false)]) v - v‖ ≤ δ)
    (g : group n (hLabel n)) :
    ‖π g v - v‖ ≤
      (2 / diagonalConstant 4 + 4 * (↑(n + 3) + 1) * elementaryConstant (diagonalConstant 4) +
        2 * ↑(n + 3) * (elementaryConstant (diagonalConstant 4) + 1)) * δ := by
  let W := π.comp (hEquiv n).toMonoidHom
  have hD (L : (Matrix (Fin 4) (Fin 4) A)ˣ) (hL : L ∈ elementary (Fin 4) A) :
      Bound W v (rightDiag (Fin (n + 3)) (leftDiag Unit L))
        ((2 / diagonalConstant 4) * δ) := by
    let g₀ := middleInSplit n ⟨L, hL⟩
    refine ⟨g₀.property, ?_⟩
    have hd := all_elements_complex (I := Fin 4) (by simp)
      (W.comp (middleInSplit n)) v δ (fun s => by
        change ‖π (hEquiv n (middleInSplit n (sigma s))) v - v‖ ≤ δ
        rw [h_sigma]
        exact hGen (.inl s)) ⟨L, hL⟩
    rw [Fintype.card_fin] at hd
    exact hd
  have hB (i : Fin (n + 3)) (j : Fin 4) : Bound W v (bSingle Unit i j (1 : A)) δ := by
    refine ⟨b_in_hSplit n i j 1, ?_⟩
    change ‖π (hEquiv n ⟨_, b_in_hSplit n i j 1⟩) v - v‖ ≤ δ
    rw [h_generator_b]
    exact hGen (.inr (.inl (i, j)))
  have hV (j : Fin 4) : Bound W v (vSingle (Fin (n + 3)) j () (1 : A)) δ := by
    refine ⟨v_in_hSplit n j 1, ?_⟩
    change ‖π (hEquiv n ⟨_, v_in_hSplit n j 1⟩) v - v‖ ≤ δ
    rw [h_generator_v]
    exact hGen (.inr (.inr j))
  exact hGenerated_bounded n π v (diagonalConstant 4) δ hD hB hV g

end Papers.LowTotalDegree.BCSHalting.EJMachineDisplacement
