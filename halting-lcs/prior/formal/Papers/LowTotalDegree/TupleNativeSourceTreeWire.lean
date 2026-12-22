module

public import Papers.LowTotalDegree.TupleNativeSourceTape
import Mathlib.Tactic

/-! The fixed binary preorder format of the source interpreter. A leaf is
`0`, and a pair is `1` followed directly by the two encoded children.
Subtree projection uses only the serialized tape, without an abstract tree. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- The exact preorder words of finite full binary trees. -/
inductive SourceTreeWord : List Bool → Prop where
  | leaf : SourceTreeWord [false]
  | pair {l r : List Bool} : SourceTreeWord l → SourceTreeWord r →
      SourceTreeWord (true :: (l ++ r))

theorem SourceTreeWord.length_balance {w : List Bool} (hw : SourceTreeWord w) :
    w.length = 2 * w.count true + 1 := by
  induction hw with
  | leaf => decide
  | @pair l r hl hr ihl ihr =>
      simp only [List.length_cons, List.length_append, List.count_cons, beq_self_eq_true,
        ite_true, List.count_append]
      omega

/-- Every strict prefix of a tree still has at least one pending node. -/
theorem SourceTreeWord.prefix_balance {w : List Bool} (hw : SourceTreeWord w)
    (n : ℕ) (hn : n < w.length) : n ≤ 2 * (w.take n).count true := by
  induction hw generalizing n with
  | leaf =>
      have hz : n = 0 := by simp only [List.length_singleton] at hn; omega
      subst n
      exact Nat.zero_le _
  | @pair l r hl hr ihl ihr =>
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
          simp only [List.length_cons, List.length_append] at hn
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true]
          by_cases hleft : n < l.length
          · rw [List.take_append_of_le_length hleft.le]
            have hb := ihl n hleft
            omega
          · have hle : l.length ≤ n := Nat.le_of_not_gt hleft
            have hright : n - l.length < r.length := by omega
            have hb := ihr (n - l.length) hright
            have he := hl.length_balance
            rw [List.take_append, List.take_of_length_le hle, List.count_append]
            omega

/-- The first position where the number of pending children is zero. -/
def nativeSourceTreeEnd (w : List Bool) : Option ℕ :=
  (List.range (w.length + 1)).find? (fun n => n == 2 * (w.take n).count true + 1)

theorem nativeSourceTreeEnd_polytime :
    ComputableInPolyTime nativeSourceTreeEnd encBits (encOption encUnary) := by
  have hr : ComputableInPolyTime (fun w : List Bool => List.range (w.length + 1))
      encBits (encList encUnary) := by fun_prop
  have hw := ComputableInPolyTime.fst encBits encUnary
  have hn := ComputableInPolyTime.snd encBits encUnary
  have ht := ComputableInPolyTime.bitsTakeWithInput hw hn
  have hc := ComputableInPolyTime.bitsCountWithInput ht (ComputableInPolyTime.const true)
  have hv := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hc))
    (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.findWithInput hr (hn.beq hv)

theorem nativeSourceTreeEnd_exact {w : List Bool} (hw : SourceTreeWord w)
    (tail : List Bool) : nativeSourceTreeEnd (w ++ tail) = some w.length := by
  rw [nativeSourceTreeEnd, List.find?_range_eq_some]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.take_append_length, beq_iff_eq]
    exact hw.length_balance
  · simp only [List.mem_range, List.length_append]
    omega
  · intro j hj
    have hb := hw.prefix_balance j hj
    rw [List.take_append_of_le_length hj.le]
    have he : j ≠ 2 * (w.take j).count true + 1 := by omega
    simp [he]

/-- Separate one serialized tree from the tape suffix, without decoding or
materializing a different tree encoding. -/
def nativeSourceTreeSplit (w : List Bool) : Option (List Bool × List Bool) :=
  (nativeSourceTreeEnd w).map (fun n => (w.take n, w.drop n))

theorem nativeSourceTreeSplit_polytime :
    ComputableInPolyTime nativeSourceTreeSplit encBits (encOption (encPair encBits encBits)) := by
  have hw := ComputableInPolyTime.fst encBits encUnary
  have hn := ComputableInPolyTime.snd encBits encUnary
  exact nativeSourceTreeEnd_polytime.optionMapWithInput
    ((ComputableInPolyTime.bitsTakeWithInput hw hn).prod
      (ComputableInPolyTime.bitsDropWithInput hw hn))

theorem nativeSourceTreeSplit_exact {w : List Bool} (hw : SourceTreeWord w)
    (tail : List Bool) : nativeSourceTreeSplit (w ++ tail) = some (w, tail) := by
  rw [nativeSourceTreeSplit, nativeSourceTreeEnd_exact hw, Option.map_some,
    List.take_append_length, List.drop_left]

/-- Project the two children of a serialized pair. -/
def nativeSourceTreePair (w : List Bool) : Option (List Bool × List Bool) :=
  if w.getD 0 false then nativeSourceTreeSplit (w.drop 1) else none

theorem nativeSourceTreePair_polytime :
    ComputableInPolyTime nativeSourceTreePair encBits (encOption (encPair encBits encBits)) := by
  have hhead := ComputableInPolyTime.bitsGetDWithInput
    (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.const 0) false
  have htail := ComputableInPolyTime.bitsDropWithInput
    (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.const 1)
  exact hhead.ite (nativeSourceTreeSplit_polytime.comp htail) (ComputableInPolyTime.const none)

theorem nativeSourceTreePair_exact {l : List Bool} (hl : SourceTreeWord l) (r : List Bool) :
    nativeSourceTreePair (true :: (l ++ r)) = some (l, r) := by
  change nativeSourceTreeSplit (l ++ r) = some (l, r)
  exact nativeSourceTreeSplit_exact hl r

end Papers.LowTotalDegree.Tuple
