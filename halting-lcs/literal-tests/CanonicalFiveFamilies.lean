import FiveFamilies
import BinaryCanonicalLaw
import BinaryFiniteSupport
import Papers.LowTotalDegree.BCSHalting.FourRelatorCompiler

set_option autoImplicit false

/-! Literal deterministic coefficient laws on the actual degree-eight,
degree-sixteen and relator subspaces. This builds the mathematical
seed law; the native emitter for its finite fields and bases is separate. -/

namespace HaltingLCS.LiteralTests

open HaltingLCS.DetectingSupport
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSRootWords
open scoped BigOperators

noncomputable section

structure QuarterSampler (V : Type) [AddCommGroup V] [Module (ZMod 2) V] where
  Seed : Type
  finiteSeeds : Fintype Seed
  nonemptySeeds : Nonempty Seed
  run : Seed → V
  detects : @Detecting Seed V finiteSeeds _ _ (1/4) run

instance {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (D : QuarterSampler V) :
    Fintype D.Seed := D.finiteSeeds

instance {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (D : QuarterSampler V) :
    Nonempty D.Seed := D.nonemptySeeds

def fromBasis {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V) : QuarterSampler V := by
  cases d with
  | zero => exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, zeroSample_detecting b _⟩
  | succ d =>
    exact ⟨CanonicalField (d+1) × CanonicalField (d+1), inferInstance, inferInstance,
      basisSample b, basisSample_detecting (Nat.zero_lt_succ d) b⟩

variable (T : Wang.TileSet)

local instance finiteTiles : Finite (TilingGenerator T.length) :=
  Finite.of_injective (FourRelatorCompiler.index T) (FourRelatorCompiler.index_injective T)

abbrev V1 := coefficients (TilingGenerator T.length) 8
abbrev V2 := coefficients (TilingGenerator T.length) 16
abbrev Rel := literalRelatorSpan T

def firstBasis : Module.Basis (Fin (Module.finrank (ZMod 2) (V1 T))) (ZMod 2) (V1 T) :=
  Module.finBasis (ZMod 2) (V1 T)

def relBasis : Module.Basis (Fin (Module.finrank (ZMod 2) (Rel T))) (ZMod 2) (Rel T) :=
  by
    letI : Module.Free (ZMod 2) (Rel T) := Module.Free.of_divisionRing (ZMod 2) (Rel T)
    exact Module.finBasis (ZMod 2) (Rel T)

def firstLaw : QuarterSampler (V1 T) := fromBasis (firstBasis T)
def relLaw : QuarterSampler (Rel T) := fromBasis (relBasis T)

def secondLaw (z : (firstLaw T).Seed × (firstLaw T).Seed) : V2 T :=
  coefficientProduct 8 8 ((firstLaw T).run z.1) ((firstLaw T).run z.2)

theorem secondLaw_detecting : Detecting (1/16) (secondLaw T) :=
  coefficient16_product_detecting (firstLaw T).run (firstLaw T).detects

def firstCoeff (a : (firstLaw T).Seed) : BinaryAlgebra (TilingGenerator T.length) :=
  ((firstLaw T).run a).val

def relCoeff (a : (relLaw T).Seed) : BinaryAlgebra (TilingGenerator T.length) :=
  ((relLaw T).run a).val.val

def secondCoeff (a : (firstLaw T).Seed × (firstLaw T).Seed) :
    BinaryAlgebra (TilingGenerator T.length) := (secondLaw T a).val

def relationSet : Set (BinaryAlgebra (TilingGenerator T.length)) :=
  Set.range (fun a : Rel T => a.val.val)

def actualWords (r : ℕ) (hr : 4 < r) (f : Family)
    (a : Seeds r hr (relLaw T).Seed (firstLaw T).Seed ((firstLaw T).Seed × (firstLaw T).Seed) f) :
    HaltingGroupWitness.Word (HaltingLCSRootWords.Name r hr (BinaryAlgebra (TilingGenerator T.length))) :=
  test r hr _ _ _ (relCoeff T) (firstCoeff T) (secondCoeff T) f a

theorem actualWords_tested (r : ℕ) (hr : 4 < r) (f : Family)
    (a : Seeds r hr (relLaw T).Seed (firstLaw T).Seed ((firstLaw T).Seed × (firstLaw T).Seed) f) :
    Tested (relationSet T) (actualWords T r hr f a) :=
  tested r hr _ _ _ (P := relationSet T) (relCoeff T) (firstCoeff T) (secondCoeff T)
    (fun z => ⟨(relLaw T).run z, rfl⟩) f a

theorem actualWords_length (r : ℕ) (hr : 4 < r) (f : Family)
    (a : Seeds r hr (relLaw T).Seed (firstLaw T).Seed ((firstLaw T).Seed × (firstLaw T).Seed) f) :
    (actualWords T r hr f a).length ≤ 5 := tested_length (actualWords_tested T r hr f a)

end

end HaltingLCS.LiteralTests
