import ExactRootValues
import MeanPatterns
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendUniform

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius commutatorElement

namespace HaltingLCS.LiteralTests
open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable
open HaltingLCS.DetectingSupport HaltingLCSExtendUniform
open SlofstraSixRows (hsDistance hsDistance_right)
open MatrixGroupWords (wordComm value_wordComm)

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable {D : Type} [Fintype D] [DecidableEq D]
variable (U : JN T r hr mark → unitary (Matrix D D ℂ))
variable (π : PairRepr (D := D) T r hr)

def rootDefect (s : ActualSeed T r hr) : ℝ :=
  hsDistance (value (decodedName T r hr mark U π) (wordFor T r hr s)) 1 ^ 2

def rootMean : ℝ :=
  ∑ s, (seedWeight r hr _ _ _ s : ℝ) * rootDefect T r hr mark U π s

theorem rootMean_eq :
    rootMean T r hr mark U π =
      ∑ s : ActualSeed T r hr, (seedWeight r hr _ _ _ s : ℝ) *
        hsDistance (value (replacePublic T r hr mark U π) (actualLiteral T r hr mark s)) 1 ^ 2 := by
  unfold rootMean rootDefect
  simp_rw [decoded_literal_value]

def firstInclude : V1 T →ₗ[ZMod 2] V2 T :=
  Submodule.inclusion (coefficients_mono (by decide : 8 ≤ 16))

def relInclude : Rel T →ₗ[ZMod 2] V2 T :=
  (firstInclude T).comp (literalRelatorSpan T).subtype

def firstUnit : V1 T :=
  ⟨1, by
    change wordElement ([] : List (TilingGenerator T.length)) ∈ V1 T
    exact word_mem_coefficients [] (by simp)⟩

theorem firstUnit_product_left (a : V1 T) :
    coefficientProduct 8 8 (firstUnit T) a = firstInclude T a := by
  apply Subtype.ext
  change 1 * a.val = a.val
  exact one_mul _

theorem firstUnit_product_right (a : V1 T) :
    coefficientProduct 8 8 a (firstUnit T) = firstInclude T a := by
  apply Subtype.ext
  change a.val * 1 = a.val
  exact mul_one _

theorem word_root_value (q : Root r hr) (a : V2 T) :
    value (decodedName T r hr mark U π) (relWord q.val.1 q.val.2 q.property a.val) =
      rootValue T r hr π q a := by
  unfold relWord letter
  rw [value_cons]
  simp [value, HaltingConjugacyWords.eval, decodedName_root]

def relPair : Root r hr := ⟨(i0 r hr,i1 r hr),h01 r hr⟩

theorem rel_defect (a : (relLaw T).Seed) :
    rootDefect T r hr mark U π ⟨.rel,a⟩ =
      hsDistance (rootValue T r hr π (relPair r hr) (relInclude T ((relLaw T).run a))) 1 ^ 2 := by
  have h : value (decodedName T r hr mark U π) (wordFor T r hr ⟨.rel,a⟩) =
      rootValue T r hr π (relPair r hr) (relInclude T ((relLaw T).run a)) :=
    word_root_value T r hr mark U π (relPair r hr) (relInclude T ((relLaw T).run a))
  exact congrArg (fun x => hsDistance x 1 ^ 2) h

theorem comm_defect (q : Compat r hr)
    (a b : (firstLaw T).Seed × (firstLaw T).Seed) :
    rootDefect T r hr mark U π ⟨.comm,q,a,b⟩ =
      hsDistance (rootValue T r hr π q.val.1 (secondLaw T a) *
        rootValue T r hr π q.val.2 (secondLaw T b))
      (rootValue T r hr π q.val.2 (secondLaw T b) *
        rootValue T r hr π q.val.1 (secondLaw T a)) ^ 2 := by
  let X := rootValue T r hr π q.val.1 (secondLaw T a)
  let Y := rootValue T r hr π q.val.2 (secondLaw T b)
  have hx : value (decodedName T r hr mark U π)
      (relWord q.val.1.val.1 q.val.1.val.2 q.val.1.property (secondCoeff T a)) = X :=
    word_root_value T r hr mark U π q.val.1 (secondLaw T a)
  have hy : value (decodedName T r hr mark U π)
      (relWord q.val.2.val.1 q.val.2.val.2 q.val.2.property (secondCoeff T b)) = Y :=
    word_root_value T r hr mark U π q.val.2 (secondLaw T b)
  have he : value (decodedName T r hr mark U π) (wordFor T r hr ⟨.comm,q,a,b⟩) = ⁅X,Y⁆ := by
    change value (decodedName T r hr mark U π)
      (wordComm (relWord q.val.1.val.1 q.val.1.val.2 q.val.1.property (secondCoeff T a))
        (relWord q.val.2.val.1 q.val.2.val.2 q.val.2.property (secondCoeff T b))) = _
    rw [value_wordComm, hx, hy]
    rfl
  calc
    _ = hsDistance ⁅X,Y⁆ 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) he
    _ = _ := congrArg (fun x => x ^ 2) (by simpa only [one_mul] using productDistance_eq X Y 1)

def chainLeft (q : Chain r hr) : Root r hr := ⟨(q.val.1,q.val.2.1),q.property.1⟩
def chainRight (q : Chain r hr) : Root r hr := ⟨(q.val.2.1,q.val.2.2),q.property.2.1⟩
def chainOut (q : Chain r hr) : Root r hr := ⟨(q.val.1,q.val.2.2),q.property.2.2⟩

theorem mul_defect (q : Chain r hr) (a b : (firstLaw T).Seed) :
    rootDefect T r hr mark U π ⟨.mul,q,a,b⟩ =
      hsDistance (rootValue T r hr π (chainLeft r hr q) (firstInclude T ((firstLaw T).run a)) *
        rootValue T r hr π (chainRight r hr q) (firstInclude T ((firstLaw T).run b)))
      (rootValue T r hr π (chainOut r hr q) (secondLaw T (a,b)) *
        rootValue T r hr π (chainRight r hr q) (firstInclude T ((firstLaw T).run b)) *
        rootValue T r hr π (chainLeft r hr q) (firstInclude T ((firstLaw T).run a))) ^ 2 := by
  let X := rootValue T r hr π (chainLeft r hr q) (firstInclude T ((firstLaw T).run a))
  let Y := rootValue T r hr π (chainRight r hr q) (firstInclude T ((firstLaw T).run b))
  let Z := rootValue T r hr π (chainOut r hr q) (secondLaw T (a,b))
  have hx : value (decodedName T r hr mark U π)
      (relWord q.val.1 q.val.2.1 q.property.1 (firstCoeff T a)) = X :=
    word_root_value T r hr mark U π (chainLeft r hr q) (firstInclude T ((firstLaw T).run a))
  have hy : value (decodedName T r hr mark U π)
      (relWord q.val.2.1 q.val.2.2 q.property.2.1 (firstCoeff T b)) = Y :=
    word_root_value T r hr mark U π (chainRight r hr q) (firstInclude T ((firstLaw T).run b))
  have hz : decodedName T r hr mark U π (.root q.val.1 q.val.2.2 q.property.2.2
      (firstCoeff T a * firstCoeff T b)) = Z :=
    decodedName_root T r hr mark U π (chainOut r hr q) (secondLaw T (a,b))
  have hW : value (decodedName T r hr mark U π) (wordFor T r hr ⟨.mul,q,a,b⟩) = ⁅X,Y⁆ * Z⁻¹ := by
    change value (decodedName T r hr mark U π) ((wordComm
      (relWord q.val.1 q.val.2.1 q.property.1 (firstCoeff T a))
      (relWord q.val.2.1 q.val.2.2 q.property.2.1 (firstCoeff T b))) ++
      [(.root q.val.1 q.val.2.2 q.property.2.2 (firstCoeff T a * firstCoeff T b),true)]) = _
    rw [value_append, value_wordComm, hx, hy]
    simp only [value, HaltingConjugacyWords.eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    change _ * (decodedName T r hr mark U π (.root q.val.1 q.val.2.2 q.property.2.2
      (firstCoeff T a * firstCoeff T b)))⁻¹ = _
    rw [hz]
    rfl
  have hd : hsDistance (⁅X,Y⁆ * Z⁻¹) 1 = hsDistance ⁅X,Y⁆ Z := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using (hsDistance_right Z (⁅X,Y⁆ * Z⁻¹) 1).symm
  calc
    _ = hsDistance (⁅X,Y⁆ * Z⁻¹) 1 ^ 2 := congrArg (fun x => hsDistance x 1 ^ 2) hW
    _ = hsDistance ⁅X,Y⁆ Z ^ 2 := congrArg (fun x => x ^ 2) hd
    _ = _ := congrArg (fun x => x ^ 2) (productDistance_eq X Y Z)

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.rel_defect
#print axioms HaltingLCS.LiteralTests.comm_defect
#print axioms HaltingLCS.LiteralTests.mul_defect
