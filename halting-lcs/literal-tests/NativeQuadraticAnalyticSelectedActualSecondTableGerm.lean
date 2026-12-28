import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSecondPermutation

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3800
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCSCornerBoundary CornerBasisTransfer CornerWordTransport
open HaltingLCS.LiteralTests HaltingLCSRootWords HaltingLCSExtendTable
open HaltingLCSExtendCornerGerm HaltingLCSExtendTraceGerm HaltingLCSExtendSplits
open HaltingLCSExtendGerm HaltingLCSExtendUniform HaltingLCSExtendInput HaltingLCSExtendWords.Base
open SlofstraSixRows BaseRestrictionGap

noncomputable section
variable (ω : Filter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r) (dim : ℕ → ℕ)
variable (Q : ∀ n, Matrix (Fin (dim n)) (Fin (dim n)) ℂ)
variable (hQ : ∀ n, (Q n).IsHermitian) (hQQ : ∀ n, Q n * Q n = Q n)
variable (hne : ∀ n, Q n ≠ 0) (B : ∀ n, CornerCoordinates (Q n))
variable (V : ∀ n, Names (T n) r hr → U (Fin (dim n)))
variable (P : ∀ n, Names (T n) r hr → CornerUnitary (Q n))
variable (ε : ℕ → ℝ) (hε : Tendsto ε ω (𝓝 0)) (hε0 : ∀ i, 0 ≤ ε i)
variable (hpol : ∀ i a, ‖(V i a).val * Q i - (P i a).val‖ / ‖Q i‖ ≤ ε i)
variable (hTab : Tendsto (fun i => tableCornerBudget (T i) r hr (V i) (Q i)) ω (𝓝 0))

local notation "rk" => fun n : ℕ => rank (B n)
local notation "name" => compressedName T r hr dim Q B P

def compressedBinaryHom : Table r →* Target ω rk :=
  TracialUnitaryQuotient.ofAsymptoticMul ω rk (fun g i => name i (.binary g))
    (compressed_table_one ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol hTab)
    (compressed_table_mul ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol hTab)

variable (R : CornerRoots ω (fun n : ℕ => rank (B n)) (fun n => V1 (T n)) (fun n => V2 (T n)) (manuscriptGeometry r hr))
variable (hinc : ∀ n a, R.includeD n a = firstInclude (T n) a)
variable (hunit : ∀ n, R.unit n = firstUnit (T n))
variable (hname : ∀ n (p : Root r hr) (a : V2 (T n)), R.T n p.val.1 p.val.2 a =
  compressedName T r hr dim Q B P n (.root p.val.1 p.val.2 p.property a.val))

include hinc hunit hname in
theorem binaryHom_agrees_ambient_unit (p : TopPair r) :
    compressedBinaryHom ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol hTab (elementaryTable r p) =
      (R.root (.inl p.val.1) (.inl p.val.2)
        (cls ω (fun n => V2 (T n)) (fun n => R.includeD n (R.unit n)))).toMul := by
  rw [R.root_cls]
  change TracialUnitaryQuotient.q ω rk (fun n => name n (.binary (elementaryTable r p))) =
    TracialUnitaryQuotient.q ω rk (fun n => R.T n (.inl p.val.1) (.inl p.val.2) (R.includeD n (R.unit n)))
  apply (TracialUnitaryQuotient.q_eq_iff ω rk _ _).mpr
  have hE (n : ℕ) : R.T n (.inl p.val.1) (.inl p.val.2) (R.includeD n (R.unit n)) =
      name n (.root (.inl p.val.1) (.inl p.val.2) (topAllowed p.property) 1) := by
    rw [hinc,hunit]
    exact hname n ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩ _
  simpa only [hE] using compressed_table_overlap ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol hTab p

include hinc hname in
theorem binaryHom_extends_permutation {S : Type}
    (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm ω (fun n => V1 (T n)))
    (hunit' : coords (basisDigit none) = cls ω (fun n => V1 (T n)) R.unit)
    (hPerm : ∀ (σ : Permutations r) (p : Root r hr) (a : ∀ n, V1 (T n)),
      Tendsto (fun n => atCorner (Q n) (permutationDifference (T n) r hr (V n) σ p (a n)) ‖Q n‖)
        ω (𝓝 0))
    (σ : Permutations r) {i j : Index r} (hij : (manuscriptGeometry r hr).Allowed i j)
    (u : BinaryAlgebra S) :
    MulAut.conj (compressedBinaryHom ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol hTab (permTable r σ))
      (((R.extensionInput coords hunit').toBase.poly hij u).toMul) =
      (((R.extensionInput coords hunit').toBase.poly (indexPerm_allowed hr σ hij) u).toMul) := by
  apply R.extend_conj coords hunit'
    (fun n => name n (.binary (permTable r σ))) (indexPerm r σ)
    (fun _ _ => indexPerm_allowed hr σ) _ hij u
  intro k l a hkl
  let p : Root r hr := ⟨(k,l),hkl⟩
  have hE (n : ℕ) : R.T n k l (R.includeD n (a n)) =
      name n (.root k l hkl (firstInclude (T n) (a n)).val) := by
    rw [hinc]
    exact hname n p _
  have hE' (n : ℕ) : R.T n (indexPerm r σ k) (indexPerm r σ l) (R.includeD n (a n)) =
      name n (.root (indexPerm r σ k) (indexPerm r σ l) (indexPerm_allowed hr σ hkl)
        (firstInclude (T n) (a n)).val) := by
    rw [hinc]
    exact hname n (relabelRoot r hr σ p) _
  simpa only [hE,hE',p,relabelRoot,NativeQuadraticAnalytic.relabelRoot] using compressed_perm_tendsto ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol σ p a
    (hPerm σ p a)

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.compressedBinaryHom
#print axioms HaltingLCS.QuadraticSelected.binaryHom_agrees_ambient_unit
#print axioms HaltingLCS.QuadraticSelected.binaryHom_extends_permutation
