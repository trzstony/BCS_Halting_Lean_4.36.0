module

public import VidickSerializedValue
import Mathlib.Tactic

/-! Attainment is preserved by the exact serialized-table adapter as
well as the unrestricted supremum. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.VidickPerfectTransport

open QuantumParallelRepetition
open ThreeVariableVerifierCore (reindex)
open LiveVerifierQuestionValue
open VidickSerializedValue VidickTaggedData TaggedRawVerifierWeights VerifierWireFormat RationalVerifierCode

def Perfect {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) : Prop := ∃ S : Strategy G, S.winProbability = 1

theorem perfect_live {X Y X' Y' A B : Type}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype A] [Fintype B]
    {G : Game X Y A B} {H : Game X' Y' A B} (E : LiveRelabel G H) :
    Perfect G ↔ Perfect H := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨reindex H S E.backX E.backY, (reindex_win E.symm S).trans hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨reindex G S E.forwardX E.forwardY, (reindex_win E S).trans hS⟩

theorem perfect_pad {X Y A B A' B' : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [Nonempty A] [Nonempty B] (G : Game X Y A B) (H : Game X Y A' B')
    (ea : A ↪ A') (eb : B ↪ B')
    (hm : H.questionWeight = G.questionWeight)
    (hf : ∀ x y a b, H.predicate x y (ea a) (eb b) = G.predicate x y a b)
    (hg : ∀ x y a b, H.predicate x y a b = true → a ∈ Set.range ea ∧ b ∈ Set.range eb) :
    Perfect G ↔ Perfect H := by
  constructor
  · rintro ⟨S, hS⟩
    let T : Strategy H := OutcomeLegalize.pushBoth S (fun _ => ea) (fun _ => eb)
    have hw : S.winProbability ≤ T.winProbability :=
      OutcomeLegalize.pushBoth_win_le S (fun _ => ea) (fun _ => eb) hm
        (fun x y a b _ hp => (hf x y a b).trans hp)
    exact ⟨T, le_antisymm T.winProbability_le_one (hS ▸ hw)⟩
  · rintro ⟨S, hS⟩
    let T : Strategy G := OutcomeLegalize.pushBoth S (fun _ => Function.invFun ea)
      (fun _ => Function.invFun eb)
    have hw : S.winProbability ≤ T.winProbability := by
      apply OutcomeLegalize.pushBoth_win_le S _ _ hm.symm
      intro x y a b _ hp
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hg x y a b hp
      rwa [Function.leftInverse_invFun ea.injective, Function.leftInverse_invFun eb.injective,
        ← hf]
    exact ⟨T, le_antisymm T.winProbability_le_one (hS ▸ hw)⟩

theorem small_perfect_raw (L : List EncodedRow) :
    Perfect (small L) ↔ Perfect (mixedGame (data L).game) := by
  refine perfect_pad (small L) (mixedGame (data L).game)
    ⟨encodeA, encodeA_injective⟩ ⟨encodeB, encodeB_injective⟩ rfl (fun _ _ _ _ => rfl) ?_
  intro p q a b hab
  have ha := (mem_acc_iff L p.val q.val a.val b.val).1
    (of_decide_eq_true ((tagged_game_predicate L p q a b).symm ▸ hab))
  obtain ⟨r, _, i, _, _, hi⟩ := ha
  have hb : b.val < 2 := (of_decide_eq_true hi).2.1
  refine ⟨⟨decodeA a.val, encode_decodeA a⟩, ⟨decide (b.val = 1), ?_⟩⟩
  apply Fin.ext
  change (encodeB (decide (b.val = 1))).val = b.val
  by_cases he : b.val = 1
  · simp [encodeB, num, he]
  · have hz : b.val = 0 := by omega
    simp [encodeB, num, hz]

theorem serialized_perfect_iff {J V : Type} [Fintype J] [Fintype V] [Encodable J]
    [Encodable V] [DecidableEq V] [Nonempty V] (C : Code J V) (L : List EncodedRow)
    (hL : L.map decode = PositiveVerifierWire.support (serialize C))
    (hN : ∀ r ∈ L, r.2.2.1 ≤ r.2.1) :
    Perfect (ThreeVariableVerifierCore.game (sampler C)) ↔ Perfect (mixedGame (data L).game) :=
  (perfect_live (pair_of_source C L hL hN)).trans (small_perfect_raw L)

end Papers.LowTotalDegree.BCSHalting.VidickPerfectTransport
