module

public import Papers.LowTotalDegree.TupleNativeLegacyResources
import Mathlib.Tactic

/-! A read-only MIPRE input head represented by a native work-tape head.
The two boundary sentinels are internal, never emitted or interpreted as
letters. Their clamps match the old finite input-position rule. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

inductive NativeLegacyCell (Sym : Type)
  | letter (s : Sym)
  | leftBoundary
  | rightBoundary

def nativeLegacyReadCell {Sym : Type} : Option (NativeLegacyCell Sym) → Option Sym
  | some (.letter s) => some s
  | _ => none

def nativeLegacyInputTape {Sym : Type} (l : List Sym) (z : ℤ) :
    Option (NativeLegacyCell Sym) :=
  if z = 0 then some .leftBoundary
  else if z = (l.length : ℤ) + 1 then some .rightBoundary
  else if 0 < z then l[(z - 1).toNat]?.map .letter else none

def nativeLegacyClampMove {Sym : Type} (c : Option (NativeLegacyCell Sym)) (m : SignType) :
    SignType :=
  match c, m with
  | some .leftBoundary, .neg => .zero
  | some .rightBoundary, .pos => .zero
  | _, m => m

theorem nativeLegacyInputTape_read {i w : ℕ} {Sym State : Type}
    {input : Fin i → List Sym} (c : MIPRELegacyTuring.MultiInputTM.Cfg i w Sym State input)
    (j : Fin i) :
    nativeLegacyReadCell (nativeLegacyInputTape (input j) (c.inputPos j).val) =
      c.inputSymbol j := by
  let p := c.inputPos j
  unfold MIPRELegacyTuring.MultiInputTM.Cfg.inputSymbol
  change nativeLegacyReadCell (nativeLegacyInputTape (input j) p.val) =
    (if h₀ : p = 0 then none else if h₁ : p.val = (input j).length + 1 then none
      else some ((input j)[p.val - 1]'(by
        have hp := p.isLt
        have hp0 : 0 < p.val := Nat.pos_of_ne_zero (fun h => h₀ (Fin.ext h))
        omega)))
  by_cases h₀ : p = 0
  · simp [nativeLegacyInputTape, nativeLegacyReadCell, h₀]
  have hp0 : 0 < p.val := Nat.pos_of_ne_zero (fun h => h₀ (Fin.ext h))
  have hz0 : (p.val : ℤ) ≠ 0 := by omega
  by_cases h₁ : p.val = (input j).length + 1
  · have hz1 : (p.val : ℤ) = ((input j).length : ℤ) + 1 := by omega
    rw [nativeLegacyInputTape, ite_eq_right hz0, ite_eq_left hz1, dite_eq_right h₀,
      dite_eq_left h₁]
    rfl
  · have hz1 : (p.val : ℤ) ≠ ((input j).length : ℤ) + 1 := by omega
    have hp : (p.val : ℤ) > 0 := by omega
    have hn : p.val - 1 < (input j).length := by have := p.isLt; omega
    have he : ((p.val : ℤ) - 1).toNat = p.val - 1 := by omega
    simp only [nativeLegacyInputTape, hz0, hz1, hp, ite_false, ite_true, he,
      getElem?_pos (input j) (p.val - 1) hn,
      Option.map_some, nativeLegacyReadCell, dite_eq_right h₀, dite_eq_right h₁]

theorem nativeLegacyInputTape_move {Sym : Type} (l : List Sym)
    (p : Fin (l.length + 2)) (m : SignType) :
    ((MIPRELegacyTuring.MultiTapeTM.moveInputPos p m).val : ℤ) =
      (p.val : ℤ) + (nativeLegacyClampMove (nativeLegacyInputTape l p.val) m).cast := by
  cases m with
  | zero =>
      have he : MIPRELegacyTuring.MultiTapeTM.moveInputPos p .zero = p :=
        MIPRELegacyTuring.MultiTapeTM.moveInputPos_zero p
      rw [he]
      generalize h : nativeLegacyInputTape l p.val = a
      cases a with
      | none => simp [nativeLegacyClampMove]
      | some a => cases a <;> simp [nativeLegacyClampMove]
  | neg =>
      by_cases h₀ : p = 0
      · subst p
        simp [MIPRELegacyTuring.MultiTapeTM.moveInputPos_leftBoundary, nativeLegacyInputTape,
          nativeLegacyClampMove]
      · have hp : 0 < p.val := Nat.pos_of_ne_zero (fun h => h₀ (Fin.ext h))
        have hz0 : (p.val : ℤ) ≠ 0 := by omega
        rw [MIPRELegacyTuring.MultiTapeTM.moveInputPos_neg_of_ne_left p h₀]
        have hm : nativeLegacyClampMove (nativeLegacyInputTape l p.val) .neg = .neg := by
          unfold nativeLegacyInputTape
          rw [ite_eq_right hz0]
          split
          · rfl
          · split
            · cases l[((p.val : ℤ) - 1).toNat]? <;> rfl
            · rfl
        rw [hm]
        change ((p.val - 1 : ℕ) : ℤ) = (p.val : ℤ) + (-1)
        omega
  | pos =>
      have hbound := p.isLt
      by_cases hp : p.val = l.length + 1
      · have h₁ : p = ⟨l.length + 1, by omega⟩ := Fin.ext hp
        have he : MIPRELegacyTuring.MultiTapeTM.moveInputPos
            (⟨l.length + 1, by omega⟩ : Fin (l.length + 2)) .pos = ⟨l.length + 1, by omega⟩ :=
          MIPRELegacyTuring.MultiTapeTM.moveInputPos_rightBoundary
        rw [h₁, he]
        have hn : (l.length : ℤ) + 1 ≠ 0 := by omega
        simp [nativeLegacyInputTape, nativeLegacyClampMove, hn]
      · have hz : (p.val : ℤ) ≠ (l.length : ℤ) + 1 := by omega
        rw [MIPRELegacyTuring.MultiTapeTM.moveInputPos_pos_of_ne_right p hp]
        have hm : nativeLegacyClampMove (nativeLegacyInputTape l p.val) .pos = .pos := by
          by_cases h0 : (p.val : ℤ) = 0
          · simp [nativeLegacyInputTape, h0, nativeLegacyClampMove]
          · simp only [nativeLegacyInputTape, h0, hz, ite_false]
            split
            · cases l[((p.val : ℤ) - 1).toNat]? <;> rfl
            · rfl
        rw [hm]
        change ((p.val + 1 : ℕ) : ℤ) = (p.val : ℤ) + 1
        omega

end Papers.LowTotalDegree.Tuple
