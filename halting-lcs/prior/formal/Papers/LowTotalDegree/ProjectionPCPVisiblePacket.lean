module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeSlots
import Mathlib.Tactic

/-! A pair of independently encoded visible questions determines its
entire projection column. Only the visible packet is used as a key. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPVisiblePacket

open ProjectionPCPShortNativeSlots ProjectionPCPNativeTicketTable

variable {X₀ Y₀ : Type} (xe : X₀ ↪ Key) (ye : Y₀ ↪ Key)
  (col : X₀ → Y₀ → Fin 4 → Bool)

def pairPacket (p : X₀ × Y₀) : Key × Key × List Bool :=
  (xe p.1, ye p.2, List.ofFn (col p.1 p.2))

def packetKey : X₀ × Y₀ ↪ Key where
  toFun p := visibleKey (pairPacket xe ye col p)
  inj' p p' h := by
    have he := visibleKey.injective h
    exact Prod.ext (xe.injective (congrArg Prod.fst he))
      (ye.injective (congrArg (fun z => z.2.1) he))

@[simp] theorem readColumn (x : X₀) (y : Y₀) (a : Fin 4) :
    (pairPacket xe ye col (x, y)).2.2[a.val]? = some (col x y a) := by
  fin_cases a <;> rfl


/-- A visible pair can have at most one column, even when it comes from
multiple hidden sampling branches. -/
theorem wrongColumn_not_in_key_range (x : X₀) (y : Y₀) (b : Fin 4 → Bool)
    (hb : b ≠ col x y) (p : X₀ × Y₀) :
    packetKey xe ye col p ≠ visibleKey (xe x, ye y, List.ofFn b) := by
  intro h
  have he : pairPacket xe ye col p = (xe x, ye y, List.ofFn b) :=
    visibleKey.injective h
  have hx : p.1 = x := xe.injective (congrArg Prod.fst he)
  have hy : p.2 = y := ye.injective (congrArg (fun z => z.2.1) he)
  have hp : p = (x, y) := Prod.ext hx hy
  subst p
  apply hb
  funext a
  have hc := congrArg (fun (z : Key × Key × List Bool) => z.2.2[a.val]?) he
  fin_cases a <;> simpa [pairPacket] using hc.symm

end Papers.LowTotalDegree.ProjectionPCPVisiblePacket
