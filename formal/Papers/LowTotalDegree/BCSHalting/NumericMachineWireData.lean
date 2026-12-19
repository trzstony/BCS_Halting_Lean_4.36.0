module

public import Papers.LowTotalDegree.BCSHalting.NumericComparisonShift
public import Papers.LowTotalDegree.BCSHalting.NumericLocalAddresses
public import Papers.LowTotalDegree.BCSHalting.NumericVerifierMass
public import Papers.LowTotalDegree.BCSHalting.NumericWireCode

/-! The entire ordered exact machine wire table, using only numeric labels,
a Boolean parity and a total code for each rational mass. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericMachineWireRows

open Primrec Encodable Turing
open NumericComparisonParity (X Y D)
open NumericComparisonSimpleLabels (cmpFirst cmpThird cmpFirst_exact cmpThird_exact
  tapeParity tapeParity_exact)
open NumericComparisonShift (cmpSecond cmpSecond_exact)
open NumericLocalAddresses (leftLocal rightLocal leftLocal_exact rightLocal_exact)
open NumericVerifierIndices
open NumericVerifierMass (tapeMass tapeMass_exact choose choose_left choose_right)
open NumericWireCode
open NumericRepetitionCount NumericRepeatedLayout
open RationalComparisonRows VerifierWireFormat PrimitiveGaussianCodes
open PrecisionMachineChecks (checks)
open MatrixMachineVerifier

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

def cmpVar (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (p : List Γ × ℕ × ℕ) : ℕ :=
  if p.2.1 = 0 then cmpFirst n k hk M (p.1, p.2.2)
  else if p.2.1 = 1 then cmpSecond e n k hk M (p.1, p.2.2)
  else cmpThird p.2.2

def tapeVar (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode) :
    (List Γ × ℕ) × ℕ → ℕ :=
  choose (fun p j => cmpVar e n k hk M (p.1, p.2, j))
    (fun p j => choose (fun p j => leftLocal e (tupleWidth n k hk M (p.1, j.unpair.1)) j p.2)
      (fun p j => rightLocal e (copies n k hk M C p.1) j p.2) (p, j))


def numericRow (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (p : List Γ × ℕ) : RowCode :=
  ⟨tapeVar e n k hk M C ((p.1,0),p.2), tapeVar e n k hk M C ((p.1,1),p.2),
    tapeVar e n k hk M C ((p.1,2),p.2), tapeParity e T n k hk M p, tapeMass e n k hk M C p⟩

def rows (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) : List RowCode :=
  (tapeIndexCodes e n k hk M C u).map (fun j => numericRow e T n k hk M C (u,j))

def positiveRows (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) : List RowCode :=
  (rows e T n k hk M C u).filter positive


end Papers.LowTotalDegree.BCSHalting.NumericMachineWireRows
