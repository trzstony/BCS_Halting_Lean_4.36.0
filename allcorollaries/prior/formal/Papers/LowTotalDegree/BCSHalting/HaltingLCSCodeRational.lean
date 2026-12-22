module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparison
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelTwoLayer
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeNamedPresentation

/-! Exact rational masses for the actual two-layer comparison and Fourier
samplers. Pushforwards are performed from the finite draw type even
though the ambient type of words is infinite. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRational

open CVY CVY.Weighted HaltingLCSCodeView HaltingLCSCodeRelations
open HaltingLCSKernelSampler HaltingLCSKernelSampler.Chosen

section Kernel

variable {F J : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype J] [Nonempty J]
  {m n : ℕ}

theorem layerLaw_rational (hm : 1 ≤ m) (μ : PMF (Fin n)) (hμ : HasRationalMass μ) :
    HasRationalMass (HaltingLCSKernelSampler.law (F := F) (J := J) hm μ) := by
  let _ : Nonempty (HaltingLCSKernelSampler.Line F m) :=
    (EndToEnd.lines_nonempty (F := F) hm).to_subtype
  unfold HaltingLCSKernelSampler.law
  apply hasRationalMass_bind (hasRationalMass_uniform _)
  intro b
  split
  · exact hasRationalMass_map _ (hasRationalMass_uniform _)
  · split
    · exact hasRationalMass_bind (hasRationalMass_uniform _) fun _ =>
        hasRationalMass_map _ (hasRationalMass_uniform _)
    · exact hasRationalMass_bind hμ fun _ => hasRationalMass_map _ (hasRationalMass_uniform _)

end Kernel

theorem chosenDraws_rational {n : ℕ} (μ : PMF (Fin n)) (hμ : HasRationalMass μ) :
    HasRationalMass (draws μ) :=
  layerLaw_rational _ μ hμ

theorem viewUniform_rational {k : ℕ} {R : Type} (V : Views k R) (r : R) :
    HasRationalMass (viewUniform V r) := by
  let _ : Nonempty (Fin (V.width r)) := ⟨⟨0, V.positive r⟩⟩
  exact hasRationalMass_uniform _

theorem shortDraws_rational {n : ℕ} (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (hμ : HasRationalMass μ) :
    HasRationalMass (shortDraws C μ) := by
  unfold shortDraws flatLaw
  exact hasRationalMass_bind (chosenDraws_rational μ hμ) fun r =>
    hasRationalMass_map _ (chosenDraws_rational _ (viewUniform_rational (views C) r))

section Game

variable {k n : ℕ} {R : Type} [Fintype R]

theorem slotLaw_rational (V : Views k R) (p : PMF R) (hp : HasRationalMass p) :
    HasRationalMass (slotLaw V p) := by
  unfold slotLaw
  apply hasRationalMass_bind hp
  intro r
  let _ : Nonempty (Fin (V.width r)) := ⟨⟨0, V.positive r⟩⟩
  exact hasRationalMass_map _ (hasRationalMass_uniform _)

theorem mixedLaw_rational (V : Views k R) (p : PMF R) (input : Fin n → Fin k)
    (μ : PMF (Fin n)) (hp : HasRationalMass p) (hμ : HasRationalMass μ) :
    HasRationalMass (mixedLaw V p input μ) := by
  unfold mixedLaw
  apply hasRationalMass_bind (hasRationalMass_uniform _)
  intro b
  split
  · exact hasRationalMass_map _ hμ
  · exact slotLaw_rational V p hp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m s : ℕ}

theorem combinedLaw_rational (V : Views k R) (p : PMF R) (ξ : PMF (Fin k))
    (locations : Fin k → Point F m) (hm : 0 < m) (hs : 0 < s)
    (hp : HasRationalMass p) (hξ : HasRationalMass ξ) :
    HasRationalMass (combinedLaw V p ξ locations hm hs) := by
  unfold combinedLaw
  apply hasRationalMass_bind (hasRationalMass_uniform _)
  intro b
  split
  · exact hasRationalMass_map _ (hasRationalMass_testLaw hξ locations hm hs)
  · apply hasRationalMass_bind hp
    intro r
    let _ : Nonempty (Fin (V.width r)) := ⟨⟨0, V.positive r⟩⟩
    exact hasRationalMass_map _ (hasRationalMass_uniform _)

end Game

section Code

open CVYBase (Bits Binary)

variable {k n d : ℕ} {R : Type} [Fintype R]

theorem gameLaw_rational (V : Views k R) (p : PMF R) (input : Fin n → Fin k)
    (μ : PMF (Fin n)) (hp : HasRationalMass p) (hμ : HasRationalMass μ) :
    HasRationalMass (gameLaw V p input μ) :=
  combinedLaw_rational V p _ _ _ _ hp (mixedLaw_rational V p input μ hp hμ)

theorem fourierDrawLaw_rational (V : Views k R) (δ : PMF (T V)) (hδ : HasRationalMass δ) :
    HasRationalMass (fourierDrawLaw V δ) := by
  unfold fourierDrawLaw
  apply hasRationalMass_bind hδ
  intro t
  apply hasRationalMass_bind (hasRationalMass_uniform _)
  intro w
  apply hasRationalMass_bind (hasRationalMass_uniform _)
  intro a
  exact hasRationalMass_map _ (hasRationalMass_uniform _)

theorem fourierLaw_rational (V : Views k R) (δ : PMF (T V)) (hδ : HasRationalMass δ) :
    HasRationalMass (fourierLaw V δ) :=
  hasRationalMass_map _ (fourierDrawLaw_rational V δ hδ)

theorem shortGameLaw_rational (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (hμ : HasRationalMass μ) :
    HasRationalMass (gameLaw (shortViews C) (shortDraws C μ) (shortInput C) μ) :=
  gameLaw_rational _ _ _ _ (shortDraws_rational C μ hμ) hμ

theorem shortFourierDrawLaw_rational (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (hμ : HasRationalMass μ) :
    HasRationalMass
      (fourierDrawLaw (shortViews C) (gameLaw (shortViews C) (shortDraws C μ) (shortInput C) μ)) :=
  fourierDrawLaw_rational _ _ (shortGameLaw_rational C μ hμ)

open HaltingLCSCodeNamedPresentation in
theorem completedCodeLaw_rational (V : Views k R) (δ : PMF (T V)) (hδ : HasRationalMass δ)
    (v : Named V → Binary d) [Nonempty (ExtraIndex v)] :
    HasRationalMass (completedLaw v (fourierLaw V δ)) :=
  completedLaw_rational _ _ _ (fourierDrawLaw_rational V δ hδ)

open HaltingLCSCodeNamedPresentation in
theorem shortCompletedLaw_rational (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (hμ : HasRationalMass μ)
    (v : Named (shortViews C) → Binary d) [Nonempty (ExtraIndex v)] :
    HasRationalMass
      (completedLaw v
        (fourierLaw (shortViews C) (gameLaw (shortViews C) (shortDraws C μ) (shortInput C) μ))) :=
  completedCodeLaw_rational _ _ (shortGameLaw_rational C μ hμ) v

end Code

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRational
