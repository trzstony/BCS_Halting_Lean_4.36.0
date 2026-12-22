import NativeCodeFourierTickets
import NativeHonestDualCatalogue

/-! Replace the complete emitted mask occurrence list with the typed
uniform three-mask expectation. The test payload is never deduplicated. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeCodeFourierTickets

open Papers.LowTotalDegree.BCSHalting
open CVYBase (Bits)
open HaltingLCS.NativeCodeFourierWords (rowOf)
open HaltingLCS.NativeBinarySelection (rowVec rowVec_getElem)
open HaltingLCS.NativeHonestDualCatalogue (rowVec_rowOf)
open HaltingLCS.NativeRootMassArithmetic (value)
open HaltingLCS.NativeCodeMaskDraws (Input Draw grid totalWidth grid_mem grid_nodup)
open scoped BigOperators

noncomputable section

private theorem rowOf_rowVec {n : ℕ} {r : List Bool} (h : r.length = n) :
    rowOf (rowVec n r) = r := by
  apply List.ext_getElem (by simp [rowOf,h])
  intro j hj hj'
  simp only [rowOf,List.getElem_ofFn]
  rw [rowVec_getElem h]
  cases r[j]'hj' <;> rfl

abbrev MaskTriple (p : Input) :=
  Bits (Fin p.2.1) × Bits (Fin p.2.2.1) × Bits (Fin p.2.2.2)

theorem card_maskTriple (p : Input) :
    Fintype.card (MaskTriple p) = 2 ^ totalWidth p := by
  simp only [MaskTriple,CVYBase.Bits,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,totalWidth,pow_add,Nat.mul_assoc]


def spell (p : Input) (a : MaskTriple p) : Draw :=
  (rowOf a.1,rowOf a.2.1,rowOf a.2.2)

theorem spell_injective (p : Input) : Function.Injective (spell p) := by
  intro a b h
  have h₁ := congrArg (rowVec p.2.1 ∘ Prod.fst) h
  have h₂ := congrArg (fun g : Draw => rowVec p.2.2.1 g.2.1) h
  have h₃ := congrArg (fun g : Draw => rowVec p.2.2.2 g.2.2) h
  exact Prod.ext (by simpa only [spell,Function.comp_apply,rowVec_rowOf] using h₁)
    (Prod.ext (by simpa only [spell,rowVec_rowOf] using h₂)
      (by simpa only [spell,rowVec_rowOf] using h₃))

theorem spell_mem (p : Input) (h : 2 ^ totalWidth p ≤ p.1) (a : MaskTriple p) :
    spell p a ∈ grid p := by
  simp [grid_mem h,spell,rowOf]

def spellEquiv (p : Input) (h : 2 ^ totalWidth p ≤ p.1) :
    MaskTriple p ≃ {d // d ∈ grid p} :=
  Equiv.ofBijective (fun a => ⟨spell p a,spell_mem p h a⟩) (by
    constructor
    · intro x y he
      exact spell_injective p (congrArg Subtype.val he)
    · intro x
      obtain ⟨h₁,h₂,h₃⟩ := (grid_mem h).mp x.property
      let a : MaskTriple p :=
        (rowVec p.2.1 x.val.1,rowVec p.2.2.1 x.val.2.1,rowVec p.2.2.2 x.val.2.2)
      refine ⟨a,Subtype.ext ?_⟩
      exact Prod.ext (rowOf_rowVec h₁) (Prod.ext (rowOf_rowVec h₂) (rowOf_rowVec h₃)))

theorem mask_grid_sum {Z : Type} [AddCommMonoid Z]
    (p : Input) (h : 2 ^ totalWidth p ≤ p.1) (cost : Draw → Z) :
    ((grid p).map cost).sum = ∑ a : MaskTriple p, cost (spell p a) := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  let e := (List.Nodup.getEquiv (grid p) (grid_nodup p)).trans (spellEquiv p h).symm
  apply Fintype.sum_equiv e
  intro i
  let E := List.Nodup.getEquiv (grid p) (grid_nodup p)
  have he := (spellEquiv p h).apply_symm_apply (E i)
  exact (congrArg (cost ∘ Subtype.val) he).symm

theorem forPacket_cost (p : Packet)
    (h : 2 ^ totalWidth p.2.1 ≤ p.2.1.1) (c : NativeCodeFourierWords.Word → ℚ) :
    ((forPacket p).map (fun t => value t.2 * c t.1)).sum =
      value p.2.2.2 *
        (∑ a : MaskTriple p.2.1, c (packDraw
          (p,spell p.2.1 a,1,2 ^ totalWidth p.2.1)).1) / (2 ^ totalWidth p.2.1 : ℕ) := by
  rw [forPacket_exact p h]
  simp only [List.map_map,Function.comp_def,value,Nat.cast_mul]
  change ((grid p.2.1).map (fun a =>
    ((p.2.2.2.1 : ℚ) / ((p.2.2.2.2 : ℚ) * (2 ^ totalWidth p.2.1 : ℕ))) *
      c (packDraw (p,a,1,2 ^ totalWidth p.2.1)).1)).sum = _
  rw [List.sum_map_mul_left,mask_grid_sum p.2.1 h]
  ring

end
end HaltingLCS.NativeCodeFourierTickets

#print axioms HaltingLCS.NativeCodeFourierTickets.forPacket_cost
