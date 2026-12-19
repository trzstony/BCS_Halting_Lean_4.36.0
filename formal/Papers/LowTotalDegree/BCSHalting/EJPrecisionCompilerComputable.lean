module

public import Papers.LowTotalDegree.BCSHalting.PrecisionMachineComputability
public import Papers.LowTotalDegree.BCSHalting.EJPrecisionBounds

/-! The concrete §6 machine compiler is total: neither a spectral bound
nor a certificate is an input. The no-case cutoff is not used here. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.EJPrecisionCompilerComputable

open Turing PrecisionMachineComputability PrecisionMachineChecks
open MatrixMachineWitness (Letter)
open HaltingGroupWitness (Word)
open PrimitiveGaussianCodes (RatCode)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

/-- Additional identity words, the four original kill words, and tolerance. -/
def compile (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (u : List Γ) : List (Word (Letter (n + 1))) × RatCode :=
  machineWireFull n k hk (EJPrecisionBounds.bounds n) M u

theorem compile_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (compile n k hk M) :=
  machineWireFull_computable n k hk (EJPrecisionBounds.bounds n) M

theorem compile_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let h := EJPrecisionBounds.bounds n
    let C := compile n k hk M u
    C.1 = (machineOutput n k hk h M u).1 ++
      List.ofFn (fun i : Fin 4 => MatrixMachineWitness.machineRelators
        (n + 1) (checks n k hk h M u) M u (.inr i)) ∧
    PrimitiveGaussianCodes.ratValue C.2 = (machineOutput n k hk h M u).2 :=
  machineWireFull_exact n k hk (EJPrecisionBounds.bounds n) M u

theorem compile_tolerance_pos (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    0 < PrimitiveGaussianCodes.ratValue (compile n k hk M u).2 :=
  machineWireFull_tolerance_pos n k hk (EJPrecisionBounds.bounds n) M u

end Papers.LowTotalDegree.BCSHalting.EJPrecisionCompilerComputable
