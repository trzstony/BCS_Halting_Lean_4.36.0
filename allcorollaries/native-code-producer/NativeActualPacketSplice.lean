import NativeKernelCompletePacketRuntime
import NativeCompleteHonestCatalogue

/-! The executable verifier and honest catalogue share the short table,
dense size, and CVY point ticket list, before any semantic transport. -/
set_option autoImplicit false
namespace HaltingLCS.NativeActualPacketSplice

open HaltingLCS.NativeRootKernelChecks (compileInput)
open HaltingLCS.NativeKernelPacketTable
open HaltingLCS.NativeKernelNestedViews (shortTable denseNameCount)
open HaltingLCS.NativeCompleteHonestCatalogue (data)
open HaltingLCS.NativeCVYDensePackets (densePackets denseIndexedDraws)
open HaltingLCS.NativeCVYPackets (bobBitID)

attribute [local irreducible] compileInput outer shortTable denseNameCount cvyMasses
  densePackets denseIndexedDraws halfCVY shortPackets

def root (x : NativeRootKernelChecks.Input) : NativeKernelPacketTable.Input := compileInput x

def size (x : NativeRootKernelChecks.Input) : ℕ :=
  denseNameCount (outer (root x))

def short (x : NativeRootKernelChecks.Input) : List NativeLegalViewPackets.CoefficientView :=
  shortTable (outer (root x))

def points (x : NativeRootKernelChecks.Input) : List NativeCVYDrawOccurrences.PointMass :=
  cvyMasses (root x,short x)

theorem data_size (x : NativeRootKernelChecks.Input) : (data x).2.1.1 = size x := by unfold data size root; rfl

theorem data_short (x : NativeRootKernelChecks.Input) : (data x).2.2 = short x := by unfold data short root; rfl

theorem data_draws (x : NativeRootKernelChecks.Input) :
    (data x).2.1.2 = denseIndexedDraws (size x,points x) := by
  unfold data size points short root
  rfl

theorem packets_eq (x : NativeRootKernelChecks.Input) :
    NativeKernelCompletePacketRuntime.packets (root x) =
      (densePackets (size x,points x)).map halfCVY ++ shortPackets bobBitID (short x) := by
  simp only [NativeKernelCompletePacketRuntime.packets, Function.comp_apply, prepare, combine, size, points, short, root]
  rfl

end HaltingLCS.NativeActualPacketSplice

#print axioms HaltingLCS.NativeActualPacketSplice.data_draws
#print axioms HaltingLCS.NativeActualPacketSplice.packets_eq
