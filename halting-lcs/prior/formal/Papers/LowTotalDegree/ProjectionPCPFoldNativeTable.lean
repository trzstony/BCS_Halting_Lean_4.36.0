module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeRows
public import Papers.LowTotalDegree.ProjectionPCPNativeTableUnpack

/-! Compose the native checked parser of explicit projection tables with
the fixed-parameter folded XOR/Bell compiler. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeTable

open Turing.MultiTapeTM ProjectionPCPNativeTicketTable ProjectionPCPNativeTableUnpack
open ProjectionPCPFoldNativeRows BCSHalting.ThreePlayerXORNative

def foldTable (k : ℕ) (kernel : List KernelRow) (t : ℕ × Tickets) : NormalizedWire :=
  foldWire k kernel (typedRows t)

theorem foldTable_polytime (k : ℕ) (kernel : List KernelRow) :
    ComputableInPolyTime (foldTable k kernel) (encPair encNat ticketsEncoding)
      nativeOutputEncoding :=
  (foldWire_polytime k kernel).comp typedRows_polytime

theorem foldTickets_polytime (k : ℕ) (kernel : List KernelRow) :
    ComputableInPolyTime (fun t => foldTable k kernel (table t)) ticketsEncoding
      nativeOutputEncoding :=
  (foldTable_polytime k kernel).comp table_polytime

end Papers.LowTotalDegree.ProjectionPCPFoldNativeTable
