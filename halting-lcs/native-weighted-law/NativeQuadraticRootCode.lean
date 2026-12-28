import NativeQuadraticLiteralBranch
import NativeActualPairedRootCode
import NativeRootCompletionExpectation
import NativeFourierTableExpectation

/-! Derive the per-root certificate from the executable Fourier
occurrences and the local catalogue, before either branch is joined.
The analytic model is supplied on the actual completed word law. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeQuadraticRootCode

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeQuadraticRowRegistry NativeQuadraticAnalytic
open NativeCodeJoinedEmitter (RootPacket codeRows scopeRows identifyRows codeExtras_mem
  codeRows_completed_cost)
open NativeCodeScopedTags (Name Raw Public identify identifyWord scopeWord scopeName scoped_public scoped_private)
open NativeCodeWeightedJoin (Word WeightedRow value expect GoodRows renameWord)
open NativeCodeFourierTickets (forTable forTable_pos)
open NativeCodeMaskDraws (totalWidth)
open NativeQuadraticFiveEmission (coeffWire coeffWire_interpret)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open NativeRootRegistry (pairCode)
open LiteralTests (Root massRat_toReal)
open scoped BigOperators

noncomputable section

open NativeActualPairedRootCode (tickets extraInput packetLabels rawCodeWord rawGenerator_injective FourierOccurrences)

variable (P : RootPacket) (C : FourierOccurrences P)

private theorem rows_fourier_eq :
    (codeRows P).1 = (tickets P).map
      (fun t => (scopeWord (P.1,identifyWord (P.2.1,t.1)), t.2)) := by
  simp only [codeRows,scopeRows,identifyRows,List.map_map,Function.comp_def]

private theorem scoped_raw (f : Generator (packetLabels P) → Name)
    (hf : ∀ g, scopeName (P.1,NativeCodeExtras.genOf (extraInput P) g) = f g)
    (w : Word (Generator (packetLabels P))) :
    scopeWord (P.1,rawCodeWord P w) = w.map (Prod.map f id) := by
  simp only [scopeWord,List.map_map]
  apply List.map_congr_left
  rintro ⟨g,b⟩ _
  change (scopeName (P.1,NativeCodeExtras.genOf (extraInput P) g),b) = (f g,b)
  rw [hf]

include C in
private theorem ticket_pos (i : Fin (tickets P).length) :
    0 < NativeRootMassArithmetic.value ((tickets P).get i).2 :=
  forTable_pos P.2.2.2 C.admitted C.positive _ (List.get_mem _ i)

private theorem fourier_support (i : Fin (tickets P).length) :
    liftWord (packetLabels P) (C.word i) ∈ (C.completed P).support := by
  let _ := C.extra_nonempty
  change _ ∈ (completedLaw (packetLabels P) (C.law.map C.word)).support
  rw [completedLaw_support]
  left
  refine ⟨C.word i, ?_, rfl⟩
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨i, ?_, rfl⟩
  intro hzero
  have hmass : 0 < (C.law i).toReal := by
    rw [C.mass_at i]
    exact_mod_cast ticket_pos P C i
  simp [hzero] at hmass

private theorem extra_support (i : ExtraIndex (packetLabels P)) :
    extraWord (packetLabels P) i ∈ (C.completed P).support := by
  let _ := C.extra_nonempty
  change _ ∈ (completedLaw (packetLabels P) (C.law.map C.word)).support
  rw [completedLaw_support]
  exact Or.inr ⟨i,rfl⟩

private theorem fourier_cost (f : Generator (packetLabels P) → Name)
    (hf : ∀ g, scopeName (P.1,NativeCodeExtras.genOf (extraInput P) g) = f g)
    (c : Word Name → ℚ) :
    (expect c (codeRows P).1 : ℝ) =
      ∑ i, (C.law i).toReal * (c ((liftWord (packetLabels P) (C.word i)).map (Prod.map f id)) : ℝ) := by
  rw [rows_fourier_eq]
  simp only [expect,List.map_map,Function.comp_def]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change (NativeRootMassArithmetic.value ((tickets P).get i).2 : ℝ) *
    (c (scopeWord (P.1,identifyWord (P.2.1,((tickets P).get i).1))) : ℝ) = _
  rw [C.mass_at i, C.identify_at i, scoped_raw P f hf]

private theorem pmf_map_equiv_at {X Y : Type} (u : PMF X) (equiv : X ≃ Y) (a : X) :
    (u.map equiv) (equiv a) = u a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact ite_eq_right fun h => hb (equiv.injective h.symm)

private theorem realExpect_map_equiv {X Y : Type} (u : PMF X) (equiv : X ≃ Y) (c : Y → ℝ) :
    realExpect (u.map equiv) c = realExpect u (c ∘ equiv) := by
  unfold realExpect
  rw [← equiv.tsum_eq (fun y => ((u.map equiv) y).toReal * c y)]
  simp only [pmf_map_equiv_at, Function.comp_apply]

section Semantic

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {mk : Finset (Fin T.length)}
variable (A : QuadraticLiteralLaw T r hr mk) (encode : ∀ q : Root r hr, CodeGen A.registry q ↪ Raw)
variable (q : Root r hr)

local notation "D" => A.registry
local notation "E" => scopedWireEmbedding D encode

def SentWord (w : Word Name) : Prop :=
  ∃ a : JointTicket D A.bases, renameWord E (jointWord D A.bases A.literal a) = w

def publicEntry (i : Fin ((D).width q)) : Raw × Public :=
  (encode q (codeDesignated D q i),publicWire D (.inr ⟨q,i⟩))

theorem scope_find_from_entries
    (h : ∀ x, x ∈ P.1.2 ↔ ∃ i, x = publicEntry A encode q i) :
    (∀ i : Fin ((D).width q),
      P.1.2.find? (fun x => x.1 == encode q (codeDesignated D q i)) =
        some (publicEntry A encode q i)) ∧
    (∀ s : CodeGen D q, proofOnly D q s →
      P.1.2.find? (fun x => x.1 == encode q s) = none) := by
  constructor
  · intro i
    have hi : (P.1.2.find? (fun x => x.1 == encode q (codeDesignated D q i))).isSome := by
      apply List.find?_isSome.mpr
      exact ⟨publicEntry A encode q i,(h _).mpr ⟨i,rfl⟩,by simp [publicEntry]⟩
    generalize he : P.1.2.find? (fun x => x.1 == encode q (codeDesignated D q i)) = out at hi ⊢
    cases out with
    | none => simp at hi
    | some x =>
      obtain ⟨j,rfl⟩ := (h x).mp (List.mem_of_find?_eq_some he)
      have hb : (publicEntry A encode q j).1 == encode q (codeDesignated D q i) :=
        List.find?_some (p := fun x : Raw × Public => x.1 == encode q (codeDesignated D q i)) he
      have hk := beq_iff_eq.mp hb
      have hj : j = i := codeDesignated_injective D q ((encode q).injective hk)
      cases hj
      rfl
  · intro s hs
    apply List.find?_eq_none.mpr
    intro x hx hk
    obtain ⟨i,rfl⟩ := (h x).mp hx
    exact hs ⟨i,(encode q).injective (beq_iff_eq.mp hk)⟩

theorem scoped_code_generator (hRoot : P.1.1 = pairCode q)
    (hPublic : ∀ i : Fin ((D).width q),
      P.1.2.find? (fun x => x.1 == encode q (codeDesignated D q i)) =
        some (encode q (codeDesignated D q i), publicWire D (.inr ⟨q,i⟩)))
    (hPrivate : ∀ s : CodeGen D q, proofOnly D q s →
      P.1.2.find? (fun x => x.1 == encode q s) = none)
    (s : CodeGen D q) :
    scopeName (P.1,encode q s) = E (codeName D q s) := by
  classical
  by_cases hs : ∃ i, codeDesignated D q i = s
  · obtain ⟨i,rfl⟩ := hs
    rw [codeName_designated]
    exact scoped_public (P.1,encode q (codeDesignated D q i)) (publicEntry A encode q i) (hPublic i)
  · rw [codeName_auxiliary D q s hs, scoped_private (P.1,encode q s) (hPrivate s hs)]
    change (Sum.inr (P.1.1,encode q s) : Name) = .inr (pairCode q,encode q s)
    rw [hRoot]

variable (chart : Generator (packetLabels P) ≃ CodeGen A.registry q)

def chartWordEquiv : Word (Generator (packetLabels P)) ≃ Word (CodeGen D q) :=
  Equiv.listEquivOfEquiv (chart.prodCongr (Equiv.refl Bool))

def readName (a : Generator (packetLabels P)) : Name :=
  E (codeName D q (chart a))

private theorem readWord (v : Word (Generator (packetLabels P))) :
    renameWord E (rename (codeName D q) (chartWordEquiv P A q chart v)) =
      v.map (Prod.map (readName P A encode q chart) id) := by
  change (((v.map (fun a => (chart a.1,a.2))).map (fun a => (codeName D q a.1,a.2))).map
    (Prod.map E id)) = _
  simp only [List.map_map]
  rfl

private theorem read_support
    (hModel : codeLaw D q = (C.completed P).map (chartWordEquiv P A q chart))
    (v : Word (Generator (packetLabels P))) (hv : v ∈ (C.completed P).support) :
    SentWord A encode (v.map (Prod.map (readName P A encode q chart) id)) := by
  have hw : chartWordEquiv P A q chart v ∈ (codeLaw D q).support := by
    rw [hModel]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨v,hv,rfl⟩
  refine ⟨.inr ⟨q,⟨_,hw⟩⟩,?_⟩
  exact readWord P A encode q chart v

private theorem exact_mean (c : Word Name → ℚ) :
    realExpect (codeLaw D q)
      (fun v => (c (renameWord E (rename (codeName D q) v)) : ℝ)) =
    ∑ w : CodeWord D q, (codeWeight D A.rational q w : ℝ) *
      (c (renameWord E (codeWord D q w)) : ℝ) := by
  classical
  let f := fun v => ((codeLaw D q) v).toReal *
    (c (renameWord E (rename (codeName D q) v)) : ℝ)
  have hf : Function.support f ⊆ (codeLaw D q).support := by
    intro v hv
    by_contra hn
    have hz : (codeLaw D q) v = 0 := by simpa [PMF.mem_support_iff] using hn
    apply hv
    simp [f,hz]
  change ∑' v, f v = _
  rw [← tsum_subtype_eq_of_support_subset hf]
  let _ : Fintype (codeLaw D q).support := ((D).presentation q).finiteLaw.fintype
  rw [tsum_fintype (L := SummationFilter.unconditional _) (fun w : (codeLaw D q).support => f w.val)]
  apply Finset.sum_congr rfl
  intro w _
  have hw : ((codeLaw D q) w.val).toReal = (codeWeight D A.rational q w : ℝ) :=
    massRat_toReal _ _ _
  exact congrArg (fun m : ℝ => m * (c (renameWord E (codeWord D q w)) : ℝ)) hw

theorem codeRows_certificate
    (hModel : codeLaw D q = (C.completed P).map (chartWordEquiv P A q chart))
    (hScope : ∀ g, scopeName (P.1,NativeCodeExtras.genOf (extraInput P) g) =
      readName P A encode q chart g) :
    (GoodRows (SentWord A encode) (codeRows P).1 ∧ GoodRows (SentWord A encode) (codeRows P).2) ∧
    (∀ c : Word Name → ℚ,
      (expect c (codeRows P).1 + expect c (codeRows P).2) / 2 =
        ∑ w : CodeWord D q, codeWeight D A.rational q w *
          c (renameWord E (codeWord D q w))) := by
  let _ := C.extra_nonempty
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t ht
    rw [rows_fourier_eq] at ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    refine ⟨ticket_pos P C i,?_⟩
    change SentWord A encode (scopeWord (P.1,identifyWord (P.2.1,((tickets P).get i).1)))
    rw [C.identify_at i, scoped_raw P _ hScope]
    exact read_support P C A encode q chart hModel _ (fourier_support P C i)
  · intro t ht
    obtain ⟨i,hi,hm⟩ := codeExtras_mem P C.widths t ht
    refine ⟨?_,?_⟩
    · change 0 < (t.2.1 : ℚ) / t.2.2
      rw [hm]
      positivity
    · rw [hi]
      change SentWord A encode (scopeWord (P.1,rawCodeWord P (extraWord (packetLabels P) i)))
      rw [scoped_raw P _ hScope]
      exact read_support P C A encode q chart hModel _ (extra_support P C i)
  · intro c
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [← exact_mean A encode q c, hModel, realExpect_map_equiv]
    change _ = realExpect (C.completed P) (fun v =>
      (c (renameWord E (rename (codeName D q) (chartWordEquiv P A q chart v))) : ℝ))
    simp only [readWord]
    exact (codeRows_completed_cost P C.widths C.law C.word _ hScope c
      (fourier_cost P C _ hScope c)).symm

end Semantic


end
end HaltingLCS.NativeQuadraticRootCode
#print axioms HaltingLCS.NativeQuadraticRootCode.scoped_code_generator
#print axioms HaltingLCS.NativeQuadraticRootCode.codeRows_certificate
