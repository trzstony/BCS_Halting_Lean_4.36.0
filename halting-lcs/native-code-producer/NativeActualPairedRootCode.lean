import NativeActualPairedCertificate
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
namespace HaltingLCS.NativeActualPairedRootCode

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeActualRootPackets NativeBasisParametricJoint NativeHaltingLCSSpecification
open NativeCodeJoinedEmitter (RootPacket codeRows scopeRows identifyRows codeExtras_mem
  codeRows_completed_cost)
open NativeCodeScopedTags (Name Raw Public identify identifyWord scopeWord scopeName scoped_public scoped_private)
open NativeCodeWeightedJoin (Word WeightedRow value expect GoodRows renameWord)
open NativeCodeFourierTickets (forTable forTable_pos)
open NativeCodeMaskDraws (totalWidth)
open NativeBasisParametricFive (coeffWire)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt coeffWire_interpret)
open NativeRootRegistry (pairCode)
open LiteralTests (Root massRat_toReal)
open scoped BigOperators

noncomputable section

abbrev tickets (P : RootPacket) := forTable P.2.2.2
abbrev extraInput (P : RootPacket) := P.2.2.1
abbrev packetLabels (P : RootPacket) := NativeCodeExtras.labels (extraInput P)
abbrev rawCodeWord (P : RootPacket) (w : Word (Generator (packetLabels P))) :
    NativeCodeExtras.Word :=
  w.map (Prod.map (NativeCodeExtras.genOf (extraInput P)) id)

theorem rawGenerator_injective (P : RootPacket) :
    Function.Injective (NativeCodeExtras.genOf (extraInput P)) := by
  intro a b h
  cases a <;> cases b <;>
    first
    | exact congrArg Generator.original (Fin.ext (congrArg (fun k : Raw => k.2.1) h))
    | exact congrArg Generator.basis (Fin.ext (congrArg (fun k : Raw => k.2.1) h))
    | exact congrArg₂ Generator.auxiliary
        (Subtype.ext (Fin.ext (congrArg (fun k : Raw => k.2.1) h)))
        (Fin.ext (congrArg (fun k : Raw => k.2.2) h))
    | simp [NativeCodeExtras.genOf,NativeCodeExtras.original,
        NativeCodeExtras.basis,NativeCodeExtras.auxiliary] at h

/-- The pre-scoping word and mass are compared at every occurrence
ordinal, including distinct occurrences that spell the same word. -/
structure FourierOccurrences (P : RootPacket) where
  widths : NativeCodeExtras.Widths (extraInput P)
  extra_nonempty : Nonempty (ExtraIndex (packetLabels P))
  admitted : ∀ t ∈ P.2.2.2, 2 ^ totalWidth t.2.1 ≤ t.2.1.1
  positive : ∀ t ∈ P.2.2.2, 0 < NativeRootMassArithmetic.value t.2.2.2
  law : PMF (Fin (tickets P).length)
  word : Fin (tickets P).length → Word (Fin (extraInput P).2.length)
  mass_at : ∀ i, (law i).toReal = (NativeRootMassArithmetic.value ((tickets P).get i).2 : ℝ)
  identify_at : ∀ i, identifyWord (P.2.1,((tickets P).get i).1) =
    rawCodeWord P (liftWord (packetLabels P) (word i))

/-- A normalized raw table supplies its own Fourier draw law. The
semantic word still comes from the catalogue, not by choosing a matching
relator from the completed law. -/
def FourierOccurrences.ofNormalized (P : RootPacket)
    (widths : NativeCodeExtras.Widths (extraInput P))
    (extra_nonempty : Nonempty (ExtraIndex (packetLabels P)))
    (admitted : ∀ t ∈ P.2.2.2, 2 ^ totalWidth t.2.1 ≤ t.2.1.1)
    (positive : ∀ t ∈ P.2.2.2, 0 < NativeRootMassArithmetic.value t.2.2.2)
    (mass_sum : ((tickets P).map (fun t => NativeRootMassArithmetic.value t.2)).sum = 1)
    (word : Fin (tickets P).length → Word (Fin (extraInput P).2.length))
    (identify_at : ∀ i, identifyWord (P.2.1,((tickets P).get i).1) =
      rawCodeWord P (liftWord (packetLabels P) (word i))) :
    FourierOccurrences P := by
  let a : Fin (tickets P).length → ℚ≥0 := fun i =>
    ⟨NativeRootMassArithmetic.value ((tickets P).get i).2,
      (forTable_pos P.2.2.2 admitted positive _ (List.get_mem _ i)).le⟩
  have ha : ∑ i, a i = 1 := by
    apply NNRat.coe_injective
    rw [NNRat.cast_sum,NNRat.cast_one]
    change (∑ i : Fin (tickets P).length, NativeRootMassArithmetic.value ((tickets P).get i).2) = 1
    rw [← List.sum_ofFn]
    exact (congrArg List.sum (List.ofFn_getElem_eq_map (tickets P)
      (fun t => NativeRootMassArithmetic.value t.2))).trans mass_sum
  refine ⟨widths,extra_nonempty,admitted,positive,CVY.Weighted.rationalLaw a ha,word,?_,identify_at⟩
  intro i
  rw [CVY.Weighted.rationalLaw,PMF.ofFintype_apply,ENNReal.toReal_ofReal]
  · rfl
  · exact_mod_cast (a i).property

variable (P : RootPacket) (C : FourierOccurrences P)

def FourierOccurrences.completed : PMF (Word (Generator (packetLabels P))) :=
  letI := C.extra_nonempty
  completedLaw (packetLabels P) (C.law.map C.word)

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
variable (A : NativeLiteralLaw T r hr mk) (encode : ∀ q : Root r hr, CodeGen A.registry q ↪ Raw)
variable (q : Root r hr)

local notation "D" => A.registry
local notation "E" => scopedWireEmbedding D encode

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
    (hModel : additiveLaw D q = (C.completed P).map (chartWordEquiv P A q chart))
    (v : Word (Generator (packetLabels P))) (hv : v ∈ (C.completed P).support) :
    SentWord A E (v.map (Prod.map (readName P A encode q chart) id)) := by
  have hw : chartWordEquiv P A q chart v ∈ (additiveLaw D q).support := by
    rw [hModel]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨v,hv,rfl⟩
  refine ⟨.inr ⟨q,⟨_,hw⟩⟩,?_⟩
  exact readWord P A encode q chart v

private theorem exact_mean (c : Word Name → ℚ) :
    realExpect (additiveLaw D q)
      (fun v => (c (renameWord E (rename (codeName D q) v)) : ℝ)) =
    ∑ w : CodeWord D q, (additiveWeight D A.rational q w : ℝ) *
      (c (renameWord E (codeWord D q w)) : ℝ) := by
  classical
  let f := fun v => ((additiveLaw D q) v).toReal *
    (c (renameWord E (rename (codeName D q) v)) : ℝ)
  have hf : Function.support f ⊆ (additiveLaw D q).support := by
    intro v hv
    by_contra hn
    have hz : (additiveLaw D q) v = 0 := by simpa [PMF.mem_support_iff] using hn
    apply hv
    simp [f,hz]
  change ∑' v, f v = _
  rw [← tsum_subtype_eq_of_support_subset hf]
  let _ : Fintype (additiveLaw D q).support := ((D).presentation q).finiteLaw.fintype
  rw [tsum_fintype (L := SummationFilter.unconditional _) (fun w : (additiveLaw D q).support => f w.val)]
  apply Finset.sum_congr rfl
  intro w _
  have hw : ((additiveLaw D q) w.val).toReal = (additiveWeight D A.rational q w : ℝ) :=
    massRat_toReal _ _ _
  exact congrArg (fun m : ℝ => m * (c (renameWord E (codeWord D q w)) : ℝ)) hw

theorem codeRows_certificate
    (hModel : additiveLaw D q = (C.completed P).map (chartWordEquiv P A q chart))
    (hScope : ∀ g, scopeName (P.1,NativeCodeExtras.genOf (extraInput P) g) =
      readName P A encode q chart g) :
    (GoodRows (SentWord A E) (codeRows P).1 ∧ GoodRows (SentWord A E) (codeRows P).2) ∧
    (∀ c : Word Name → ℚ,
      (expect c (codeRows P).1 + expect c (codeRows P).2) / 2 =
        ∑ w : CodeWord D q, additiveWeight D A.rational q w *
          c (renameWord E (codeWord D q w))) := by
  let _ := C.extra_nonempty
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t ht
    rw [rows_fourier_eq] at ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    refine ⟨ticket_pos P C i,?_⟩
    change SentWord A E (scopeWord (P.1,identifyWord (P.2.1,((tickets P).get i).1)))
    rw [C.identify_at i, scoped_raw P _ hScope]
    exact read_support P C A encode q chart hModel _ (fourier_support P C i)
  · intro t ht
    obtain ⟨i,hi,hm⟩ := codeExtras_mem P C.widths t ht
    refine ⟨?_,?_⟩
    · change 0 < (t.2.1 : ℚ) / t.2.2
      rw [hm]
      positivity
    · rw [hi]
      change SentWord A E (scopeWord (P.1,rawCodeWord P (extraWord (packetLabels P) i)))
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

section Actual

variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)
variable (p : RawInput) (q : Root manuscriptRank manuscriptRank_gt)

attribute [local irreducible] tiles register actualRegistryRows
  NativeCompleteHonestCatalogue.catalogue NativeKernelCompletePacketRuntime.packets

def pairedRootPacket : RootPacket :=
  NativeRootPacketWiring.packet NativeKernelCompletePacketRuntime.packets
    NativeCompleteHonestCatalogue.catalogue ((register eq es p).2.length,pairCode q,
      actualRegistryRows (tiles eq es p) (register eq es p).1.2 (register eq es p).2 q)

local notation "P₀" => pairedRootPacket eq es p q

theorem pairedRootPacket_key : (P₀).1.1 = pairCode q := rfl

theorem pairedRootPacket_rows : codeRows P₀ = pairedRootCodeAt eq es p q := rfl

private theorem pairedRootPacket_scope : (P₀).1.2 =
    (NativeRootPacketWiring.origins (pairCode q,
      actualRegistryRows (tiles eq es p) (register eq es p).1.2 (register eq es p).2 q)).map
      (fun o => NativeHonestDesignated.entry ((P₀).2.1,o)) := rfl

def pairedInputTag (i : ℕ) : NativeCodeFourierWords.Name :=
  NativeHonestDesignated.inputTag (NativeCVYPackets.bobBitID i)

def pairedCodeWireOfCharts (models : PairedModels eq es p)
    (chart : ∀ u : Root manuscriptRank manuscriptRank_gt,
      Generator (packetLabels (pairedRootPacket eq es p u)) ≃
        CodeGen (pairedLiteralLaw eq es p models).registry u) :
    PairedCodeWire eq es p models :=
  fun u => ⟨NativeCodeExtras.genOf (extraInput (pairedRootPacket eq es p u)) ∘ (chart u).symm,
    (rawGenerator_injective (pairedRootPacket eq es p u)).comp (chart u).symm.injective⟩

theorem pairedCodeWireOfCharts_apply (models : PairedModels eq es p)
    (chart : ∀ u : Root manuscriptRank manuscriptRank_gt,
      Generator (packetLabels (pairedRootPacket eq es p u)) ≃
        CodeGen (pairedLiteralLaw eq es p models).registry u)
    (g : Generator (packetLabels P₀)) :
    pairedCodeWireOfCharts eq es p models chart q (chart q g) =
      NativeCodeExtras.genOf (extraInput P₀) g := by
  change NativeCodeExtras.genOf (extraInput P₀) ((chart q).symm (chart q g)) = _
  rw [Equiv.symm_apply_apply]

theorem paired_scope_entries (models : PairedModels eq es p)
    (encode : PairedCodeWire eq es p models)
    (hDest : ∀ i : Fin ((pairedLiteralLaw eq es p models).registry.width q),
      encode q (codeDesignated (pairedLiteralLaw eq es p models).registry q i) =
        identify ((P₀).2.1,pairedInputTag i.val))
    (x : Raw × Public) :
    x ∈ (P₀).1.2 ↔ ∃ i, x = publicEntry (pairedLiteralLaw eq es p models) encode q i := by
  let A := pairedLiteralLaw eq es p models
  let R := pairedRowRegistry eq es p
  let L := actualRegistryRows (tiles eq es p) (register eq es p).1.2 (register eq es p).2 q
  let z := (pairCode q,L)
  have hAt (i : Fin L.length) :
      NativeHonestDesignated.entry ((P₀).2.1,NativeRootPacketWiring.origin (pairCode q,L.get i,i.val)) =
        publicEntry A encode q i := by
    have hc : coeffWire (A.registry.label q i) = (L.get i).1 :=
      coeffWire_interpret (tiles eq es p) _ (R.widthExact q _ (List.get_mem L i))
    change (identify ((P₀).2.1,pairedInputTag i.val),
      (Sum.inl ((pairCode q).1,(pairCode q).2,(L.get i).1) : Public)) =
      (encode q (codeDesignated A.registry q i),
        (Sum.inl ((pairCode q).1,(pairCode q).2,coeffWire (A.registry.label q i)) : Public))
    exact Prod.ext (hDest i).symm (congrArg (fun a => (Sum.inl ((pairCode q).1,(pairCode q).2,a) : Public)) hc.symm)
  have hOrigins : NativeRootPacketWiring.origins z =
      List.ofFn (fun i : Fin L.length => NativeRootPacketWiring.origin (pairCode q,L.get i,i.val)) := by
    apply List.ext_getElem (by simp [NativeRootPacketWiring.origins,z])
    intro j hj hk
    rw [List.getElem_ofFn]
    exact NativeRootPacketWiring.origins_at z ⟨j,by simpa [NativeRootPacketWiring.origins,z] using hj⟩
  let f := fun o : NativeHonestDesignated.Origin => NativeHonestDesignated.entry ((P₀).2.1,o)
  let g := fun i : Fin L.length => NativeRootPacketWiring.origin (pairCode q,L.get i,i.val)
  have hList : (P₀).1.2 = List.ofFn (fun i : Fin L.length => publicEntry A encode q i) :=
    (pairedRootPacket_scope eq es p q).trans
      ((congrArg (List.map f) hOrigins).trans
        ((List.map_ofFn (f := g) (g := f)).trans (congrArg List.ofFn (funext hAt))))
  exact (congrArg (fun l : List (Raw × Public) => x ∈ l) hList).to_iff.trans
    (List.mem_ofFn.trans (exists_congr (fun _ => eq_comm)))

theorem pairedRootCodeCertificate_of_occurrences
    (models : PairedModels eq es p) (encode : PairedCodeWire eq es p models)
    (C : FourierOccurrences P₀)
    (chart : Generator (packetLabels P₀) ≃ CodeGen (pairedLiteralLaw eq es p models).registry q)
    (hModel : additiveLaw (pairedLiteralLaw eq es p models).registry q =
      (C.completed P₀).map (chartWordEquiv P₀ (pairedLiteralLaw eq es p models) q chart))
    (hEncode : ∀ g, encode q (chart g) = NativeCodeExtras.genOf (extraInput P₀) g)
    (hDest : ∀ i : Fin ((pairedLiteralLaw eq es p models).registry.width q),
      encode q (codeDesignated (pairedLiteralLaw eq es p models).registry q i) =
        identify ((P₀).2.1,pairedInputTag i.val)) :
    PairedRootCodeCertificate eq es p models encode q := by
  let A := pairedLiteralLaw eq es p models
  obtain ⟨hPublic,hPrivate⟩ := scope_find_from_entries P₀ A encode q
    (paired_scope_entries eq es p q models encode hDest)
  have hScope (g : Generator (packetLabels P₀)) :
      scopeName ((P₀).1,NativeCodeExtras.genOf (extraInput P₀) g) =
        readName P₀ A encode q chart g := by
    rw [← hEncode g]
    exact scoped_code_generator P₀ A encode q (pairedRootPacket_key eq es p q)
      hPublic hPrivate (chart g)
  obtain ⟨hGood,hMean⟩ := codeRows_certificate P₀ C A encode q chart hModel hScope
  rw [pairedRootPacket_rows eq es p q] at hGood hMean
  exact ⟨hGood,hMean⟩

end Actual
end
end HaltingLCS.NativeActualPairedRootCode

#print axioms HaltingLCS.NativeActualPairedRootCode.scoped_code_generator
#print axioms HaltingLCS.NativeActualPairedRootCode.FourierOccurrences.ofNormalized
#print axioms HaltingLCS.NativeActualPairedRootCode.codeRows_certificate
#print axioms HaltingLCS.NativeActualPairedRootCode.pairedRootPacket_rows
#print axioms HaltingLCS.NativeActualPairedRootCode.paired_scope_entries
#print axioms HaltingLCS.NativeActualPairedRootCode.pairedCodeWireOfCharts_apply
#print axioms HaltingLCS.NativeActualPairedRootCode.pairedRootCodeCertificate_of_occurrences
