import NativeMIPFairGame
import VidickGameValueBridge

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeMIPFairGame
open Matrix WithLp
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open scoped Kronecker InnerProductSpace
noncomputable section

abbrev Questions (d : FairData) := Fin (nX d + 1)
abbrev Answers (d : FairData) := Fin (nA d + 1)

def mixed (d : FairData) : QuantumParallelRepetition.Game
    (Questions d) (Questions d) (Answers d) (Answers d) :=
  ⟨(base d).game.μ,(base d).game.μ_nonneg,(base d).game.μ_sum_one,(base d).game.D⟩

theorem pure_contraction {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB] (G : QuantumParallelRepetition.Game X Y A B)
    (ψ : EuclideanSpace ℂ (dA × dB)) (hψ : ‖ψ‖ = 1)
    (P : X → POVM A dA) (Q : Y → POVM B dB)
    (x : X) (y : Y) (a : A) (b : B) :
    (pureVectorStrategy G ψ hψ P Q).outcomeProbability x y a b =
      (star (ofLp ψ) ⬝ᵥ (((P x).effect a ⊗ₖ (Q y).effect b) *ᵥ ofLp ψ)).re := by
  rw [pureVectorStrategy_outcomeProbability,quadraticExpectation,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.ofLp_toEuclideanCLM]
  exact congrArg Complex.re (dotProduct_comm _ _)

theorem common_dimension (d : FairData) (S : S d) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (z : Fin m × Fin m → ℂ), (star z ⬝ᵥ z) = 1 ∧
      ∃ (P : Questions d → POVM (Answers d) (Fin m))
        (Q : Questions d → POVM (Answers d) (Fin m)),
        ∀ x y a b,
          (star z ⬝ᵥ (((P x).effect a ⊗ₖ (Q y).effect b) *ᵥ z)).re =
          (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re := by
  let z : EuclideanSpace ℂ (Fin S.dA × Fin S.dB) := toLp 2 S.ψ
  let hz : ‖z‖ = 1 := VidickGameValueBridge.norm_unit S.ψ S.ψ_unit
  let P := VidickGameValueBridge.ofProjectors S.PA
  let Q := VidickGameValueBridge.ofProjectors S.PB
  have hP (x : Questions d) (a : Answers d) :
      (P x).effect a * (P x).effect a = (P x).effect a := S.PA.projective x a
  have hQ (y : Questions d) (b : Answers d) :
      (Q y).effect b * (Q y).effect b = (Q y).effect b := S.PB.projective y b
  obtain ⟨m,z',hz',P',Q',_,_,h⟩ :=
    BaseSchmidtPreparation.square_pure_form (G := mixed d) z hz P Q
      (fun _ => 0) (fun _ => 0) hP hQ (fun _ _ => True)
      (fun _ => trivial) (fun _ _ h => (h trivial).elim)
  have hu := VidickGameValueBridge.dot_unit z' hz'
  have hm : 0 < m := by
    by_contra hzero
    have hmz : m = 0 := by omega
    subst m
    simp [dotProduct] at hu
  refine ⟨m,hm,ofLp z',hu,P',Q',?_⟩
  intro x y a b
  have hh := h x y a b
  rw [pure_contraction,pure_contraction] at hh
  exact hh

end
end HaltingLCS.NativeMIPFairGame

#print axioms HaltingLCS.NativeMIPFairGame.common_dimension
