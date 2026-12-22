import NativeTableSerializationPrimrec

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
namespace HaltingLCS.NativeExplicitTableHalting
open Turing.MultiTapeTM.Universal
open NativeTableInterpreterCodec NativeTableSerializationPrimrec
private def inverseSearch {α : Type} [Primcodable α] (g : α → ℕ) (n : ℕ) : Part α :=
  Nat.rfindOpt fun k => (Encodable.decode (α := α) k).bind fun x =>
    if g x = n then some x else none

private theorem inverseSearch_partrec {α : Type} [Primcodable α] {g : α → ℕ}
    (hg : Primrec g) : Partrec (inverseSearch g) := by
  apply Partrec.rfindOpt
  apply Primrec₂.to_comp
  apply Primrec₂.mk
  exact Primrec.option_bind (Primrec.decode.comp Primrec.snd)
    ((Primrec.cond
      ((Primrec.eq.comp (hg.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).decide)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂.of_eq
        (fun a x => by split <;> simp_all))

private theorem inverseSearch_correct {α : Type} [Primcodable α] {g : α → ℕ}
    (hg : Function.Injective g) (x : α) : inverseSearch g (g x) = Part.some x := by
  have ex : (inverseSearch g (g x)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    exact ⟨Encodable.encode x, x, by simp⟩
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem ex)
  cases hd : Encodable.decode (α := α) k with
  | none => simp [hd] at hk
  | some z =>
    by_cases hz : g z = g x
    · have he : z = (inverseSearch g (g x)).get ex := by simpa [hd, hz, eq_comm] using hk
      exact Part.eq_some_iff.mpr (by simpa only [← he, hg hz] using Part.get_mem ex)
    · simp [hd, hz] at hk

def program (n : ℕ) : Part ℕ :=
  (inverseSearch (fun d : Desc => pack (eDesc d)) n.unpair.1).bind fun d =>
  (inverseSearch pack n.unpair.2).bind fun w =>
  (d.eval (w.map Bool.toNat)).map fun _ => 0

private theorem unpackWords_partrec : Partrec (inverseSearch (α := List Bool) pack) :=
  inverseSearch_partrec pack_primrec

private theorem unpackDescs_partrec :
    Partrec (inverseSearch (fun d : Desc => pack (eDesc d))) :=
  inverseSearch_partrec (pack_primrec.comp desc_primrec)

private theorem bitInput_primrec : Primrec (fun w : List Bool => w.map Bool.toNat) := by
  exact Primrec.list_map Primrec.id
    (((Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)) :
        Primrec (fun p : List Bool × Bool => bif p.2 then 1 else 0)).to₂.of_eq
        (fun _ b => by cases b <;> rfl))

private theorem interpret_partrec :
    Partrec (fun p : (ℕ × Desc) × List Bool => (p.1.2.eval (p.2.map Bool.toNat)).map (fun _ => (0 : ℕ))) := by
  let arg : (ℕ × Desc) × List Bool → Desc × List ℕ :=
    fun p => (p.1.2, p.2.map Bool.toNat)
  have harg : Primrec arg :=
    Primrec.pair (Primrec.snd.comp Primrec.fst) (bitInput_primrec.comp Primrec.snd)
  have h : Partrec (fun p => (arg p).1.eval (arg p).2) :=
    Partrec.comp (g := arg) Desc.partrec_eval harg.to_comp
  have hout : Computable₂ (fun (_ : (ℕ × Desc) × List Bool) (_ : List ℕ) => (0 : ℕ)) :=
    (Primrec.const (α := ((ℕ × Desc) × List Bool) × List ℕ) 0).to₂.to_comp
  exact Partrec.map h hout

private theorem interpretWord_partrec :
    Partrec (fun p : ℕ × Desc => (inverseSearch pack p.1.unpair.2).bind fun w =>
      (p.2.eval (w.map Bool.toNat)).map fun _ => (0 : ℕ)) :=
  (unpackWords_partrec.comp
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to_comp).bind
      (show Partrec₂ (fun (p : ℕ × Desc) (w : List Bool) =>
        (p.2.eval (w.map Bool.toNat)).map fun _ => (0 : ℕ)) from interpret_partrec)

theorem program_partrec : Nat.Partrec program := by
  apply Partrec.nat_iff.mp
  unfold program
  exact (unpackDescs_partrec.comp (Primrec.fst.comp Primrec.unpair).to_comp).bind
    (show Partrec₂ (fun (n : ℕ) (d : Desc) => (inverseSearch pack n.unpair.2).bind fun w =>
      (d.eval (w.map Bool.toNat)).map fun _ => (0 : ℕ)) from interpretWord_partrec)

theorem program_correct (d : Desc) (w : List Bool) :
    (program (Nat.pair (pack (eDesc d)) (pack w))).Dom ↔ (d.eval (w.map Bool.toNat)).Dom := by
  have hinj : Function.Injective pack := fun _ _ h => by
    simpa only [unpack_pack] using congrArg unpack h
  have hd := inverseSearch_correct (g := fun d : Desc => pack (eDesc d)) (hinj.comp eDesc.injective) d
  simp [program, hd, inverseSearch_correct hinj]

end HaltingLCS.NativeExplicitTableHalting
