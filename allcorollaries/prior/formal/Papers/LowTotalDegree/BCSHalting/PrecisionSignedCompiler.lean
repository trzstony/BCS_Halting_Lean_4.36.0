module

public import Papers.LowTotalDegree.BCSHalting.EJPrecisionCompilerComputable
import Mathlib.Tactic

/-! The actual involutory words are computable too: double every letter
with the specified sign-dependent order, and append the one marked relator. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSignedCompiler

open Turing Primrec
open HaltingGroupWitness (Word expand a j wordInverse markedRelators)
open MatrixMachineWitness (markedWord machineRelators)
open PrecisionMachineChecks (machineOutput checks)
open PrimitiveGaussianCodes (RatCode ratValue)

theorem expand_rec {I : Type} [Primcodable I] : Primrec (expand (I := I)) := by
  let X := List (I × Bool) × (I × Bool)
  have h (b c : Bool) : Primrec fun z : X =>
      ([Sum.inl (z.2.1, b), Sum.inl (z.2.1, c)] : List (HaltingGroupWitness.Letter I)) :=
    list_cons.comp (sumInl.comp ((fst.comp snd).pair (const b)))
      (list_cons.comp (sumInl.comp ((fst.comp snd).pair (const c))) (const []))
  have hStep : Primrec₂ fun (_l : List (I × Bool)) (p : I × Bool) =>
      if p.2 then
        ([Sum.inl (p.1, true), Sum.inl (p.1, false)] : List (HaltingGroupWitness.Letter I))
      else [Sum.inl (p.1, false), Sum.inl (p.1, true)] :=
    (Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true))
      (h true false) (h false true)).to₂
  exact list_flatMap .id hStep

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

abbrev Alphabet (n : ℕ) := HaltingGroupWitness.Letter (MatrixMachineWitness.Letter (n + 1))

def distinguished (n : ℕ) : List (Alphabet n) :=
  let W := markedWord (n + 1)
  expand W ++ [a _] ++ expand (wordInverse W) ++ [a _, j _]

def signed (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (u : List Γ) : List (List (Alphabet n)) × RatCode :=
  let raw := EJPrecisionCompilerComputable.compile n k hk M u
  (raw.1.map expand ++ [distinguished n], raw.2)

theorem signed_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (signed n k hk M) := by
  have hp := EJPrecisionCompilerComputable.compile_computable n k hk M
  have hM : Primrec fun L : List (Word (MatrixMachineWitness.Letter (n + 1))) =>
      L.map expand ++ [distinguished n] :=
    list_append.comp (list_map .id (expand_rec.comp snd).to₂) (const _)
  exact (hM.to_comp.comp (Computable.fst.comp hp)).pair (Computable.snd.comp hp)

theorem signed_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let h := EJPrecisionBounds.bounds n
    let C := machineOutput n k hk h M u
    let R := MatrixMachineBase.signedRelators (n + 1) (checks n k hk h M u) M u
    (signed n k hk M u).1 =
      List.ofFn (fun i : Fin C.1.length => R (.inl (.inl i))) ++
      List.ofFn (fun i : Fin 4 => R (.inl (.inr i))) ++ [R (.inr ())] ∧
    ratValue (signed n k hk M u).2 = C.2 := by
  let C := machineOutput n k hk (EJPrecisionBounds.bounds n) M u
  have h := EJPrecisionCompilerComputable.compile_exact n k hk M u
  have hList : List.map expand C.1 = (List.ofFn fun i => expand (C.1.get i)) := by
    simpa only [List.map_ofFn, Function.comp_def, List.get_eq_getElem] using
      congrArg (List.map expand) (List.ofFn_getElem (xs := C.1)).symm
  refine ⟨?_, h.2⟩
  change List.map expand (EJPrecisionCompilerComputable.compile n k hk M u).1 ++
    [distinguished n] = _
  rw [h.1, List.map_append, List.map_ofFn]
  exact congrArg (fun L => L ++ _ ++ _) hList

end Papers.LowTotalDegree.BCSHalting.PrecisionSignedCompiler
