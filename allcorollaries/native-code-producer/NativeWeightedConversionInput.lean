import NativeFinitePresentationAlphabet
import GadgetMassFidelity
import GadgetProbability
import Papers.LowTotalDegree.BCSHalting.SlofstraSixRows

set_option autoImplicit false
set_option maxHeartbeats 450000
namespace HaltingLCS.NativeWeightedConversion

open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (value)
open NativeFinitePresentationAlphabet (Alphabet liftWord marker_supported row_supported)
open NativeCodeWeightedJoin (renameWord)
open NativeLocalTemplates
open SlofstraSixRows (hsDistance)
open Matrix
open scoped BigOperators

noncomputable section

abbrev Input := NativeCodeWeightedJoin.EncodedInput ℕ

def rel (z : Input) (i : Fin z.1.length) : NativeCodeWeightedJoin.Word (Alphabet z) :=
  liftWord z (z.1.get i).1 (row_supported z _ (List.get_mem _ _))

def marker (z : Input) : NativeCodeWeightedJoin.Word (Alphabet z) :=
  NativeFinitePresentationAlphabet.liftMarker z

def weight (z : Input) (i : Fin z.1.length) : ℚ := ratMass (z.1.get i).2

def Valid (L : ℕ) (z : Input) : Prop :=
  (∃ a : ℕ, z.2 = [(a,false)]) ∧
  (∀ r ∈ z.1, r.1.length ≤ L ∧ ValidMass r.2 ∧ 0 < ratMass r.2) ∧
  ∑ i : Fin z.1.length, weight z i = 1

def FiniteWitness (z : Input) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : Alphabet z → Q),
    (∀ i, value f (rel z i) = 1) ∧ value f (marker z) ≠ 1

def MeanDefect (z : Input) (δ : ℝ) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (u : Alphabet z → unitary (Matrix D D ℂ)),
    1/2 ≤ hsDistance (value u (marker z)) 1 →
    δ ≤ ∑ i : Fin z.1.length, (weight z i : ℝ) * hsDistance (value u (rel z i)) 1 ^ 2

theorem rel_restore (z : Input) (i : Fin z.1.length) :
    renameWord Subtype.val (rel z i) = (z.1.get i).1 :=
  NativeFinitePresentationAlphabet.liftWord_restore _ _ _

theorem rel_length (z : Input) (i : Fin z.1.length) :
    (rel z i).length = (z.1.get i).1.length := by
  simpa [renameWord] using congrArg List.length (rel_restore z i)

theorem marker_length (z : Input) :
    (marker z).length = z.2.length := by
  simpa [marker, renameWord] using
    congrArg List.length (NativeFinitePresentationAlphabet.liftMarker_restore z)


end
end HaltingLCS.NativeWeightedConversion
