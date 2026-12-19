module

public import Papers.LowTotalDegree.TupleNativeSourceTreeList
public import Papers.LowTotalDegree.TupleNativeMIPREGateRead
import Mathlib.Tactic

/-! Exact native readback of the cited Cook–Levin circuit descriptor. The entire serialized
packet is consumed; malformed gate, list or numeral shapes are rejected. On well-formed
descriptors a public arity/gate-count cap preserves every original index. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

def nativeSourceGateWordsRead (p : ℕ × List (List Bool)) : Option (List NativeRawClauseGate) :=
  let gs := p.2.map (fun w => nativeSourceGateRead (p.1,w))
  if gs.all Option.isSome then some (gs.map (fun g => g.getD (1,0,0))) else none

theorem nativeSourceGateWordsRead_polytime :
    ComputableInPolyTime nativeSourceGateWordsRead (encPair encUnary (encList encBits))
      (encOption (encList nativeRawClauseGateEncoding)) := by
  let enc := encPair encUnary (encList encBits)
  let encOpt := encOption nativeRawClauseGateEncoding
  let encVals := encList encOpt
  have hwords : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.2) enc
      (encList encBits) := .snd _ _
  have hdata : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => (p.1.1,p.2))
      (encPair enc encBits) (encPair encUnary encBits) := by unfold enc; fun_prop
  have hmap := ComputableInPolyTime.mapWithInput hwords
    (f := fun p w => nativeSourceGateRead (p.1,w)) (nativeSourceGateRead_polytime.comp hdata)
  have hvalid :=
    ComputableInPolyTime.allWithInput (encA := encOpt) (test := fun (_ : List _) v => v.isSome)
      (ComputableInPolyTime.id' (encIn := encVals))
      (ComputableInPolyTime.optionIsSome (.snd encVals encOpt))
  have hnorm := ComputableInPolyTime.mapWithInput (encA := encOpt)
    (f := fun (_ : List _) v => v.getD (1,0,0)) (ComputableInPolyTime.id' (encIn := encVals))
    ((ComputableInPolyTime.snd encVals encOpt).optionGetDWithInput (.const (1,0,0)))
  exact ((hvalid.ite ((ComputableInPolyTime.optionSome _).comp hnorm) (.const none)).comp hmap)

def nativeSourceGateListRead (p : ℕ × List Bool) : Option (List NativeRawClauseGate) :=
  (nativeSourceTreeList p.2).elim none (fun w => nativeSourceGateWordsRead (p.1,w))

theorem nativeSourceGateListRead_polytime :
    ComputableInPolyTime nativeSourceGateListRead (encPair encUnary encBits)
      (encOption (encList nativeRawClauseGateEncoding)) := by
  unfold nativeSourceGateListRead
  exact (nativeSourceTreeList_polytime.comp (.snd encUnary encBits)).optionElimWithInput
    (.const none) (nativeSourceGateWordsRead_polytime.comp (by fun_prop))

def nativeSourceCircuitBody (p : ℕ × (List Bool × List Bool)) :
    Option (ℕ × List NativeRawClauseGate) :=
  (nativeSourceNatRead (p.1,p.2.1)).elim none fun n =>
    (nativeSourceGateListRead (p.1,p.2.2)).map (fun gs => (n,gs))

def nativeSourceCircuitRead (p : ℕ × List Bool) : Option (ℕ × List NativeRawClauseGate) :=
  (nativeSourceTreePair p.2).elim none (fun q => nativeSourceCircuitBody (p.1,q))

def nativeSourceCircuitReadEncoding : (ℕ × List NativeRawClauseGate) ↪ List Bool :=
  encPair encUnary (encList nativeRawClauseGateEncoding)

private theorem nativeSourceCircuitBody_polytime :
    ComputableInPolyTime nativeSourceCircuitBody (encPair encUnary (encPair encBits encBits))
      (encOption nativeSourceCircuitReadEncoding) := by
  let enc := encPair encUnary (encPair encBits encBits)
  have h₁ : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => (p.1,p.2.1))
      enc (encPair encUnary encBits) := by unfold enc; fun_prop
  have h₂ : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × ℕ =>
      (p.1.1,p.1.2.2)) (encPair enc encUnary) (encPair encUnary encBits) := by
    unfold enc
    fun_prop
  have hval : ComputableInPolyTime
      (fun p : ((ℕ × (List Bool × List Bool)) × ℕ) × List NativeRawClauseGate =>
        (p.1.2,p.2)) (encPair (encPair enc encUnary) (encList nativeRawClauseGateEncoding))
      nativeSourceCircuitReadEncoding := by
    unfold nativeSourceCircuitReadEncoding
    fun_prop
  exact (nativeSourceNatRead_polytime.comp h₁).optionElimWithInput (.const none)
    ((nativeSourceGateListRead_polytime.comp h₂).optionMapWithInput hval)

theorem nativeSourceCircuitRead_polytime :
    ComputableInPolyTime nativeSourceCircuitRead (encPair encUnary encBits)
      (encOption nativeSourceCircuitReadEncoding) := by
  unfold nativeSourceCircuitRead
  exact (nativeSourceTreePair_polytime.comp (.snd encUnary encBits)).optionElimWithInput
    (.const none) (nativeSourceCircuitBody_polytime.comp (by fun_prop))

open MIPRE.SAT

private theorem sourceTreeListWire_mipre_ofList (ws : List Gate) :
    sourceTreeListWire (ws.map (fun g => g.toData.toBits)) = (MIPRE.Cost.encode ws).toBits := by
  induction ws with
  | nil => rfl
  | cons g gs ih =>
      change true :: (g.toData.toBits ++ sourceTreeListWire (gs.map _)) =
        (MIPRE.Cost.Data.cons g.toData (MIPRE.Cost.encode gs)).toBits
      rw [ih]
      rfl

private theorem nativeSourceGateWordsRead_mipre (cap : ℕ) (gs : List Gate) :
    nativeSourceGateWordsRead (cap,gs.map (fun g => g.toData.toBits)) =
      some (gs.map (mipreCappedGate cap)) := by
  unfold nativeSourceGateWordsRead
  have hgs : (gs.map (fun g => g.toData.toBits)).map (fun w => nativeSourceGateRead (cap,w)) =
      (gs.map (mipreCappedGate cap)).map some := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro g _
    exact nativeSourceGateRead_mipre cap g
  change (if _ then _ else _) = _
  rw [hgs]
  have h (ws : List NativeRawClauseGate) :
      (ws.map some).all Option.isSome = true ∧
        ((ws.map some).map (fun g => g.getD (1,0,0))) = ws := by
    induction ws with
    | nil => exact ⟨rfl,rfl⟩
    | cons g gs ih =>
        simpa only [List.map_cons, List.all_cons, Option.isSome_some, Bool.true_and,
          Option.getD_some, List.cons.injEq, true_and] using ih
  rw [(h _).1, ite_eq_left rfl, (h _).2]

theorem nativeSourceGateListRead_mipre (cap : ℕ) (gs : List Gate) :
    nativeSourceGateListRead (cap,(MIPRE.Cost.encode gs).toBits) =
      some (gs.map (mipreCappedGate cap)) := by
  unfold nativeSourceGateListRead
  rw [← sourceTreeListWire_mipre_ofList, nativeSourceTreeList_exact,
    Option.elim_some, nativeSourceGateWordsRead_mipre]
  intro w hw
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hw
  exact mipreSerializedData_tree g.toData

theorem nativeSourceCircuitRead_mipre (cap : ℕ) (C : Circuit) :
    nativeSourceCircuitRead (cap,(MIPRE.Cost.encode C).toBits) =
      some (min cap C.inputs,C.gates.map (mipreCappedGate cap)) := by
  rw [nativeSourceCircuitRead, nativeSourceCircuitPair_mipre, Option.elim_some,
    nativeSourceCircuitBody, nativeSourceNatRead_mipre, Option.elim_some,
    nativeSourceGateListRead_mipre, Option.map_some]

theorem nativeSourceCircuitRead_mipre_exact {cap : ℕ} (C : Circuit)
    (hC : C.WellFormed) (hi : C.inputs ≤ cap) (hg : C.size ≤ cap) :
    nativeSourceCircuitRead (cap,(MIPRE.Cost.encode C).toBits) =
      some (C.inputs,mipreNativeGates C) := by
  rw [nativeSourceCircuitRead_mipre, Nat.min_eq_right hi]
  congr 1
  unfold mipreNativeGates mipreRawGates
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun g hm => ?_
  apply mipreCappedGate_eq
  · intro i he
    exact ((hC.inputs_lt i (he ▸ hm)).le).trans hi
  · intro i href
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
    have hj' : j < C.size := hj
    subst g
    exact ((hC.refs_lt j hj i href).le.trans hj'.le).trans hg

end Papers.LowTotalDegree.Tuple
