import NativeGeneralComparisonAdapters
import NativeCodeScopedTags
import NativeCodeExtrasCorrect
import NativeHonestDualCatalogue
import NativeCVYOccurrenceLaw
import NativeCodeFourierTickets
import NativeOccurrenceMeasure

/- Source: NativeGeneralComparisonCatalogueBridge.lean -/

/-! The ordinal decoding used by the actual catalogue lookup.  The
extension off-catalogue is irrelevant when the word is covered. -/
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting.CVYFullWordWalk (Word)
open HaltingLCS.NativeCodeScopedTags (Catalogue identifyWord identify)
open HaltingLCS.NativeCodeFourierWords (Name)
open HaltingLCS.NativeCodeExtras (original)

noncomputable section
variable {Γ : Type}

def catalogueEmbedding (c : Catalogue) (hN : c.Nodup) (e : Γ ↪ Name)
    (hC : ∀ a ∈ c, a ∈ Set.range e) : Fin c.length ↪ Γ where
  toFun i := (hC _ (List.get_mem c i)).choose
  inj' i j h := by
    apply hN.injective_get
    exact ((hC _ (List.get_mem c i)).choose_spec).symm.trans
      ((congrArg e h).trans ((hC _ (List.get_mem c j)).choose_spec))

theorem catalogueEmbedding_key (c : Catalogue) (hN : c.Nodup) (e : Γ ↪ Name)
    (hC : ∀ a ∈ c, a ∈ Set.range e) (i : Fin c.length) :
    e (catalogueEmbedding c hN e hC i) = c.get i := (hC _ (List.get_mem c i)).choose_spec

def activeOrdinal (c : Catalogue) (default : Fin c.length) (a : Name) : Fin c.length := by
  let _ : BEq Name := instBEqOfDecidableEq
  exact if h : a ∈ c then ⟨c.idxOf a, List.idxOf_lt_length_iff.mpr h⟩ else default

theorem activeOrdinal_get (c : Catalogue) (default : Fin c.length) (a : Name) (ha : a ∈ c) :
    c.get (activeOrdinal c default a) = a := by
  let _ : BEq Name := instBEqOfDecidableEq
  rw [activeOrdinal, dite_eq_left ha]
  exact List.idxOf_get _

theorem activeOrdinal_val (c : Catalogue) (default : Fin c.length) (a : Name) (ha : a ∈ c) :
    (activeOrdinal c default a).val = @List.idxOf Name instBEqOfDecidableEq a c := by
  simp only [activeOrdinal, dite_eq_left ha]

def activeCatalogueWord (c : Catalogue) (d : Fin c.length) (w : Word Name) :
    Word (Fin c.length) := renameWord (activeOrdinal c d) w

theorem activeCatalogueWord_length (c : Catalogue) (d : Fin c.length) (w : Word Name) :
    (activeCatalogueWord c d w).length = w.length := by
  simp only [activeCatalogueWord, renameWord, List.length_map]

theorem activeCatalogueWord_exact (c : Catalogue) (hN : c.Nodup) (e : Γ ↪ Name)
    (hC : ∀ a ∈ c, a ∈ Set.range e) (d : Fin c.length) (w : Word Name)
    (hw : ∀ a ∈ w, a.1 ∈ c) :
    renameWord e (renameWord (catalogueEmbedding c hN e hC) (activeCatalogueWord c d w)) = w := by
  simp only [activeCatalogueWord, renameWord, List.map_map]
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply, catalogueEmbedding_key, activeOrdinal_get c d a.1 (hw a ha),
    id_eq]

theorem activeCatalogueWord_identify (c : Catalogue) (d : Fin c.length) (w : Word Name)
    (hw : ∀ a ∈ w, a.1 ∈ c) :
    renameWord (fun i : Fin c.length => original i.val) (activeCatalogueWord c d w) =
      identifyWord (c,w) := by
  simp only [activeCatalogueWord, renameWord, identifyWord, List.map_map]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply, identify, activeOrdinal_val c d a.1 (hw a ha)]

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.activeCatalogueWord_exact
#print axioms HaltingLCS.NativeGeneralComparison.activeCatalogueWord_identify


/- Source: NativeGeneralComparisonQuestionCodec.lean -/

/-! The exact public encoding of the chart names. A question is paired
with a nonzero mask in its own width. The one-bit questions use one wire
position, not the whole residue field. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open CVYBase (Bits Binary pulledMask)
open HaltingLCSCodeView (Views CombinedTest combinedAlice combinedBob)
open NativeCodeFourierWords (Name Mask rowOf)
open NativeBinarySelection (rowVec rowVec_getElem bitValue)
open NativeHonestDualCatalogue (rowVec_rowOf)
open Papers.LowTotalDegree.Tuple (nativeFieldBit)

noncomputable section

variable {F R : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {k m s : ℕ} {V : Views k R} (C : Chart F s V)

def leftWidth : AQuestion F k m s R → ℕ
  | .inl _ => C.coeffWidth
  | .inr r => C.legalWidth r

def rightWidth : BobQuestion F k m s → ℕ
  | .inl _ => C.fieldWidth
  | .inr _ => 1

def checkWidth : CombinedTest V F m s → ℕ
  | .inl (.inl _) => C.fieldWidth
  | .inl (.inr _) => 1
  | .inr _ => 1

def oneIndex : Fin 1 ≃ Unit :=
  ⟨fun _ => (),fun _ => 0,fun _ => Subsingleton.elim _ _,fun _ => rfl⟩

def leftIndex (a : AQuestion F k m s R) : Fin (leftWidth C a) ≃ IxA C a := by
  cases a <;> exact Equiv.refl _

def rightIndex (b : BobQuestion F k m s) : Fin (rightWidth C b) ≃ IxB C b := by
  cases b
  · exact Equiv.refl _
  · exact oneIndex

def checkIndex (t : CombinedTest V F m s) : Fin (checkWidth C t) ≃ IxW C t := by
  rcases t with (_ | _) | _
  · exact Equiv.refl _
  · exact oneIndex
  · exact oneIndex

def maskWire {I : Type} {d : ℕ} (e : Fin d ≃ I) (p : Bits I) : Mask :=
  rowOf (p ∘ e)

theorem maskWire_length {I : Type} {d : ℕ} (e : Fin d ≃ I) (p : Bits I) :
    (maskWire e p).length = d := by simp [maskWire,rowOf]

theorem maskWire_injective {I : Type} {d : ℕ} (e : Fin d ≃ I) :
    Function.Injective (maskWire e) := by
  intro x y h
  have he := congrArg (rowVec d) h
  simp only [maskWire,rowVec_rowOf] at he
  exact e.surjective.injective_comp_right he

theorem maskWire_any {I : Type} {d : ℕ} (e : Fin d ≃ I) (p : Bits I) :
    (maskWire e p).any id = true ↔ p ≠ 0 := by
  change (rowOf (p ∘ e)).any (fun b => b) = true ↔ p ≠ 0
  rw [NativeCodeFourierWords.rowOf_any]
  constructor
  · intro h hp
    exact h (by rw [hp]; rfl)
  · intro h hp
    apply h; funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hp j

theorem rowOf_rowVec (d : ℕ) (p : Mask) (hp : p.length = d) :
    rowOf (rowVec d p) = p := by
  apply List.ext_getElem (by simp [rowOf,hp])
  intro i hi hj
  have h : i < d := by omega
  simp only [rowOf,List.getElem_ofFn]
  change nativeFieldBit (rowVec d p ⟨i,h⟩) = p[i]
  rw [rowVec_getElem hp]
  cases p[i] <;> rfl

theorem maskWire_of_length {I : Type} {d : ℕ} (e : Fin d ≃ I) (w : Mask)
    (hw : w.length = d) : ∃ p : Bits I, maskWire e p = w := by
  let p : Bits I := rowVec d w ∘ e.symm
  refine ⟨p,?_⟩
  unfold maskWire
  have hv : p ∘ e = rowVec d w := by funext i; simp [p]
  rw [hv,rowOf_rowVec _ _ hw]

theorem maskWire_has_preimage {I : Type} {d : ℕ} (e : Fin d ≃ I) (w : Mask)
    (hw : w.length = d) (hNZ : w.any id = true) :
    ∃ p : {p : Bits I // p ≠ 0}, maskWire e p.val = w := by
  obtain ⟨p,he⟩ := maskWire_of_length e w hw
  refine ⟨⟨p, (maskWire_any e p).mp ?_⟩,he⟩
  rw [he]
  exact hNZ

variable (aCode : AQuestion F k m s R ↪ ℕ) (bCode : BobQuestion F k m s ↪ ℕ)

def nameWire : Named C m → Name
  | .inl ⟨a,p⟩ => (false,aCode a,maskWire (leftIndex C a) p.val)
  | .inr ⟨b,p⟩ => (true,bCode b,maskWire (rightIndex C b) p.val)

theorem nameWire_injective : Function.Injective (nameWire C aCode bCode) := by
  rintro (⟨a,x⟩ | ⟨a,x⟩) (⟨b,y⟩ | ⟨b,y⟩) h
  · have hab := aCode.injective (congrArg (fun n : Name => n.2.1) h)
    subst b
    have hx : x = y := Subtype.ext <| maskWire_injective (leftIndex C a)
      (congrArg (fun n : Name => n.2.2) h)
    cases hx
    rfl
  · have hF : false = true := congrArg Prod.fst h
    cases hF
  · have hF : true = false := congrArg Prod.fst h
    cases hF
  · have hab := bCode.injective (congrArg (fun n : Name => n.2.1) h)
    subst b
    have hx : x = y := Subtype.ext <| maskWire_injective (rightIndex C a)
      (congrArg (fun n : Name => n.2.2) h)
    cases hx
    rfl

def nameEmbedding : Named C m ↪ Name :=
  ⟨nameWire C aCode bCode,nameWire_injective C aCode bCode⟩

theorem nameWire_bitTag (j : Fin k) :
    nameWire C aCode bCode (bitTag C m j) = (true,bCode (.inr j),[true]) := rfl

theorem nameWire_left_range (a : AQuestion F k m s R) (w : Mask)
    (hw : w.length = leftWidth C a) (hNZ : w.any id = true) :
    (false,aCode a,w) ∈ Set.range (nameWire C aCode bCode) := by
  obtain ⟨p,hp⟩ := maskWire_has_preimage (leftIndex C a) w hw hNZ
  exact ⟨leftTag C a p, congrArg (fun t => (false,aCode a,t)) hp⟩

theorem nameWire_right_range (b : BobQuestion F k m s) (w : Mask)
    (hw : w.length = rightWidth C b) (hNZ : w.any id = true) :
    (true,bCode b,w) ∈ Set.range (nameWire C aCode bCode) := by
  obtain ⟨p,hp⟩ := maskWire_has_preimage (rightIndex C b) w hw hNZ
  exact ⟨rightTag C b p, congrArg (fun t => (true,bCode b,t)) hp⟩

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.nameEmbedding
#print axioms HaltingLCS.NativeGeneralComparison.nameWire_left_range
#print axioms HaltingLCS.NativeGeneralComparison.nameWire_right_range


/- Source: NativeGeneralComparisonPacketCost.lean -/

/-! Exact cost disintegration for the existing executable Fourier-mask
enumerator. The outer packet law can be composed with this mean without
reindexing or merging its occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace HaltingLCS.NativeGeneralComparison

open NativeCVYOccurrenceLaw (expectation mass)
open NativeRootMassArithmetic (Fraction)
open NativeCodeFourierTickets (Packet Questions Matrices Ticket forPacket forTable packDraw pulledControls)
open NativeCodeFourierWords (Word fourierWord)

noncomputable section

abbrev PacketCore := Questions × NativeCodeMaskDraws.Input × Matrices

def getCore (p : Packet) : PacketCore := (p.1,p.2.1,p.2.2.1)

def addMass (c : PacketCore) (w : Fraction) : Packet := (c.1,c.2.1,c.2.2,w)

def rawDrawWord (c : PacketCore) (a : NativeCodeMaskDraws.Draw) : Word :=
  NativeCodeFourierWords.fourierWord (pulledControls (addMass c (1,1),a,1,1))

def packetCost (c : PacketCore) (f : Word → ℝ) : ℝ :=
  ((NativeCodeMaskDraws.grid c.2.1).map (fun a =>
    ((1 : ℝ) / (NativeCodeMaskDraws.grid c.2.1).length) * f (rawDrawWord c a))).sum

theorem packetDraw_mass (p : Packet) (a : NativeCodeMaskDraws.Ticket) :
    mass (packDraw (p,a)).2 = mass p.2.2.2 * mass a.2 := by
  simp only [packDraw,mass,Nat.cast_mul]
  exact mul_div_mul_comm _ _ _ _

theorem packetDraw_word (p : Packet) (a : NativeCodeMaskDraws.Ticket) :
    (packDraw (p,a)).1 = rawDrawWord (getCore p) a.1 := rfl

theorem forPacket_expectation (p : Packet) (f : Word → ℝ) :
    expectation (forPacket p) f = mass p.2.2.2 * packetCost (getCore p) f := by
  unfold expectation forPacket packetCost
  simp only [List.map_map,Function.comp_def,packetDraw_mass,packetDraw_word,mul_assoc]
  rw [List.sum_map_mul_left]
  simp [NativeCodeMaskDraws.draws,Function.comp_def,mass,getCore]

theorem forTable_expectation (ps : List Packet) (f : Word → ℝ) :
    expectation (forTable ps) f =
      expectation (ps.map (fun p => (getCore p,p.2.2.2))) (fun c => packetCost c f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have he : expectation (forTable (p :: ps)) f =
        expectation (forPacket p) f + expectation (forTable ps) f := by
      simp only [forTable,List.flatMap_cons,expectation,List.map_append,List.sum_append]
    rw [he,forPacket_expectation,ih]
    rfl

theorem packetCost_admitted (c : PacketCore) (f : Word → ℝ)
    (h : 2 ^ NativeCodeMaskDraws.totalWidth c.2.1 ≤ c.2.1.1) :
    packetCost c f = (1 / (((2 : ℕ)^NativeCodeMaskDraws.totalWidth c.2.1 : ℕ) : ℝ)) *
      ((NativeCodeMaskDraws.grid c.2.1).map (fun a => f (rawDrawWord c a))).sum := by
  unfold packetCost
  rw [List.sum_map_mul_left,
    (NativeCodeMaskDraws.grid_length h).trans (NativeCodeMaskDraws.denominator_eq c.2.1).symm]

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.forTable_expectation
#print axioms HaltingLCS.NativeGeneralComparison.packetCost_admitted


/- Source: NativeGeneralComparisonRawSupport.lean -/

/-! All nonzero masks spelled in a runtime packet have the exact width of
their question. Thus question-level catalogue coverage suffices for every
expanded word, including the XOR masks. -/
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeGeneralComparison

open NativeCodeScopedTags (Catalogue)
open NativeCodeFourierTickets (Packet Ticket forPacket forTable forPacket_exact pulledControls)
open NativeCodeFourierWords (Signed Mask letter fourierWord)
open NativeCodePulledMasks (pull)

private theorem letter_member (a : Signed) (side : Bool) (id : ℕ) (m : Mask) (sgn : Bool)
    (h : a ∈ letter side id m sgn) : a.1 = (side,id,m) ∧ m.any (fun b => b) = true := by
  unfold letter at h
  split at h
  · rename_i hm
    obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl,hm⟩
  · contradiction

theorem packet_word_support (c : Catalogue) (p : Packet)
    (hAdmit : 2 ^ NativeCodeMaskDraws.totalWidth p.2.1 ≤ p.2.1.1)
    (hL : p.2.2.1.1.length = p.2.1.2.2.1)
    (hR : p.2.2.1.2.length = p.2.1.2.2.2)
    (hLeft : ∀ m : Mask, m.length = p.2.1.2.2.1 → m.any id = true →
      (false,p.1.1,m) ∈ c)
    (hRight : ∀ m : Mask, m.length = p.2.1.2.2.2 → m.any id = true →
      (true,p.1.2,m) ∈ c)
    (w : Ticket) (hw : w ∈ forPacket p) (a : Signed) (ha : a ∈ w.1) :
    a.1 ∈ c := by
  rw [forPacket_exact p hAdmit] at hw
  obtain ⟨⟨w,t,u⟩,hgrid,rfl⟩ := List.mem_map.mp hw
  obtain ⟨_,ht,hu⟩ := (NativeCodeMaskDraws.grid_mem hAdmit).mp hgrid
  let ml := pull (p.2.2.1.1,w)
  let mr := pull (p.2.2.1.2,w)
  have hlt : (t.zipWith Bool.xor ml).length = p.2.1.2.2.1 := by
    simp [List.length_zipWith,ht,ml,pull,hL]
  have hru : (u.zipWith Bool.xor mr).length = p.2.1.2.2.2 := by
    simp [List.length_zipWith,hu,mr,pull,hR]
  change a ∈ letter false p.1.1 (t.zipWith Bool.xor ml) true ++
    letter false p.1.1 t false ++ letter true p.1.2 u true ++
    letter true p.1.2 (u.zipWith Bool.xor mr) false at ha
  simp only [List.mem_append,or_assoc] at ha
  rcases ha with ha | ha | ha | ha
  · obtain ⟨hk,hn⟩ := letter_member _ _ _ _ _ ha
    rw [hk]
    exact hLeft _ hlt hn
  · obtain ⟨hk,hn⟩ := letter_member _ _ _ _ _ ha
    rw [hk]
    exact hLeft _ ht hn
  · obtain ⟨hk,hn⟩ := letter_member _ _ _ _ _ ha
    rw [hk]
    exact hRight _ hu hn
  · obtain ⟨hk,hn⟩ := letter_member _ _ _ _ _ ha
    rw [hk]
    exact hRight _ hru hn

theorem forTable_word_support (c : Catalogue) (ps : List Packet)
    (h : ∀ p ∈ ps,
      2 ^ NativeCodeMaskDraws.totalWidth p.2.1 ≤ p.2.1.1 ∧
      p.2.2.1.1.length = p.2.1.2.2.1 ∧ p.2.2.1.2.length = p.2.1.2.2.2 ∧
      (∀ m : Mask, m.length = p.2.1.2.2.1 → m.any id = true → (false,p.1.1,m) ∈ c) ∧
      (∀ m : Mask, m.length = p.2.1.2.2.2 → m.any id = true → (true,p.1.2,m) ∈ c))
    (w : Ticket) (hw : w ∈ forTable ps) (a : Signed) (ha : a ∈ w.1) :
    a.1 ∈ c := by
  obtain ⟨p,hp,hw'⟩ := List.mem_flatMap.mp hw
  obtain ⟨hb,hl,hr,hl',hr'⟩ := h p hp
  exact packet_word_support c p hb hl hr hl' hr' w hw' a ha

end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.forTable_word_support


/- Source: NativeGeneralComparisonMaskGrid.lean -/

/-! The runtime grid, after lossless Boolean encoding, enumerates each
triple of typed masks once at exactly uniform mass. -/
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open CVYBase (Bits)
open scoped BigOperators

noncomputable section

variable {I A B : Type} {w a b : ℕ}
variable (e₁ : Fin w ≃ I) (e₂ : Fin a ≃ A) (e₃ : Fin b ≃ B)

def maskTuple : Bits I × Bits A × Bits B → NativeCodeMaskDraws.Draw :=
  fun x => (maskWire e₁ x.1,maskWire e₂ x.2.1,maskWire e₃ x.2.2)

theorem maskTuple_injective : Function.Injective (maskTuple e₁ e₂ e₃) := by
  intro x y h
  exact Prod.ext (maskWire_injective e₁ (congrArg Prod.fst h))
    (Prod.ext (maskWire_injective e₂ (congrArg (fun i : NativeCodeMaskDraws.Draw => i.2.1) h))
      (maskWire_injective e₃ (congrArg (fun i : NativeCodeMaskDraws.Draw => i.2.2) h)))

theorem grid_mem_iff_maskTuple (budget : ℕ) (h : 2^(w+a+b) ≤ budget)
    (d : NativeCodeMaskDraws.Draw) :
    d ∈ NativeCodeMaskDraws.grid (budget,w,a,b) ↔
      ∃ x, maskTuple e₁ e₂ e₃ x = d := by
  rw [NativeCodeMaskDraws.grid_mem (p := (budget,w,a,b)) h]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨u,hu⟩ := maskWire_of_length e₁ d.1 h₁
    obtain ⟨v,hv⟩ := maskWire_of_length e₂ d.2.1 h₂
    obtain ⟨z,hz⟩ := maskWire_of_length e₃ d.2.2 h₃
    exact ⟨(u,v,z), Prod.ext hu (Prod.ext hv hz)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨maskWire_length e₁ x.1,maskWire_length e₂ x.2.1,maskWire_length e₃ x.2.2⟩

variable [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B]

theorem grid_expect_of_masks (budget : ℕ) (h : 2^(w+a+b) ≤ budget)
    (f : NativeCodeMaskDraws.Draw → ℝ) :
    (1 / (((2 : ℕ)^(w+a+b) : ℕ) : ℝ)) *
      ((NativeCodeMaskDraws.grid (budget,w,a,b)).map f).sum =
      𝔼 x : Bits I × Bits A × Bits B, f (maskTuple e₁ e₂ e₃ x) := by
  classical
  let g := NativeCodeMaskDraws.grid (budget,w,a,b)
  have hN := NativeCodeMaskDraws.grid_nodup (budget,w,a,b)
  have he : g.toFinset = Finset.univ.image (maskTuple e₁ e₂ e₃) := by
    ext z
    simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and,g]
    exact grid_mem_iff_maskTuple e₁ e₂ e₃ budget h z
  have hcard : Fintype.card (Bits I × Bits A × Bits B) = 2^(w+a+b) := by
    have ht := congrArg Finset.card he
    rw [List.toFinset_card_of_nodup hN,Finset.card_image_of_injective _
      (maskTuple_injective e₁ e₂ e₃),Finset.card_univ] at ht
    exact ht.symm.trans ((NativeCodeMaskDraws.grid_length (p := (budget,w,a,b)) h).trans
      (NativeCodeMaskDraws.denominator_eq _).symm)
  change (1 / (((2 : ℕ)^(w+a+b) : ℕ) : ℝ)) * (g.map f).sum = _
  rw [← List.sum_toFinset _ hN, he, Finset.sum_image (maskTuple_injective e₁ e₂ e₃).injOn]
  rw [Fintype.expect_eq_sum_div_card,hcard]
  ring

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.grid_expect_of_masks


/- Source: NativeGeneralComparisonCoreSupport.lean -/

/-! Exact occurrence-law identity implies both directions of support
coverage. In particular, budget bounds need only hold on emitted packets;
they then hold at every supported charted test. -/
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open HaltingLCSCodeNamedPresentation (realExpect realExpect_map_finite)
open NativeCodeFourierTickets (Packet)
open NativeCVYOccurrenceLaw (expectation mass)
open NativeOccurrenceMeasure (emitLaw emitLaw_exact)
open scoped BigOperators

noncomputable section

/-- Common-target laws compare arbitrary real costs, even when the target
alphabet is infinite and only the two source laws are finite. -/
theorem map_eq_of_costs {A B T : Type} [Fintype A] [Fintype B]
    (p : PMF A) (q : PMF B) (f : A → T) (g : B → T)
    (h : ∀ c : T → ℝ, bitRealExpect p (c ∘ f) = bitRealExpect q (c ∘ g)) :
    p.map f = q.map g := by
  classical
  apply PMF.ext
  intro w
  let c (x : T) : ℝ := if x = w then 1 else 0
  have eval_single (r : PMF T) : realExpect r c = (r w).toReal := by
    unfold realExpect
    rw [tsum_eq_single w]
    · simp [c]
    · intro x hx
      simp [c,hx]
  have he := h c
  change (∑ d, (p d).toReal * c (f d)) = (∑ d, (q d).toReal * c (g d)) at he
  rw [← realExpect_map_finite,← realExpect_map_finite,eval_single,eval_single] at he
  exact (ENNReal.toReal_eq_toReal_iff' ((p.map f).apply_ne_top w) ((q.map g).apply_ne_top w)).mp he

variable {T : Type} [Fintype T]
variable (ps : List Packet) (q : PMF T) (f : T → PacketCore)
variable (hNonneg : ∀ p ∈ ps, 0 ≤ mass p.2.2.2)
variable (hTotal : (ps.map (fun p => mass p.2.2.2)).sum = 1)
variable (h : ∀ c : PacketCore → ℝ,
  expectation (ps.map (fun p => (getCore p,p.2.2.2))) c = bitRealExpect q (c ∘ f))

def packetOccurrenceLaw : PMF (Fin ps.length) :=
  emitLaw ps (fun p => mass p.2.2.2) hNonneg hTotal

include h in
theorem packetCore_law : (packetOccurrenceLaw ps hNonneg hTotal).map (getCore ∘ ps.get) =
    q.map f := by
  apply map_eq_of_costs
  intro c
  rw [← h]
  simpa only [expectation,List.map_map,Function.comp_def,packetOccurrenceLaw] using
    (emitLaw_exact ps (fun p => mass p.2.2.2) getCore c hNonneg hTotal)

include hNonneg hTotal h in
theorem supported_core_is_emitted (t : T) (ht : t ∈ q.support) :
    ∃ p ∈ ps, getCore p = f t := by
  have he : f t ∈ (q.map f).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨t,ht,rfl⟩
  rw [← packetCore_law ps q f hNonneg hTotal h] at he
  obtain ⟨i,_,hi⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact ⟨ps.get i,List.get_mem ps i,hi⟩

include hNonneg hTotal h in
theorem emitted_positive_core_supported (p : Packet) (hp : p ∈ ps)
    (hPos : 0 < mass p.2.2.2) : ∃ t ∈ q.support, f t = getCore p := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  have hpi : i ∈ (packetOccurrenceLaw ps hNonneg hTotal).support := by
    rw [PMF.mem_support_iff,packetOccurrenceLaw,emitLaw,PMF.ofFintype_apply,hi]
    exact (ENNReal.ofReal_pos.mpr hPos).ne'
  have he : getCore p ∈ ((packetOccurrenceLaw ps hNonneg hTotal).map (getCore ∘ ps.get)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨i,hpi,congrArg getCore hi⟩
  rw [packetCore_law ps q f hNonneg hTotal h] at he
  exact (PMF.mem_support_map_iff _ _ _).mp he

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.packetCore_law
#print axioms HaltingLCS.NativeGeneralComparison.supported_core_is_emitted
#print axioms HaltingLCS.NativeGeneralComparison.emitted_positive_core_supported


/- Source: NativeGeneralComparisonHonestLabels.lean -/

/-! A precise interface from executable honest answer rows to the
chart's coefficient labels. Reading one coordinate of the emitted
label is reading that mask against the honest basis answer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open CVYBase (Bits Binary pulledMask)
open HaltingLCSCodeView (Views Word restrict)
open NativeCodeFourierWords (Name Mask)
open NativeCodeExtras (labels)
open NativeHonestDualCatalogue (Question Entry honestRows label ordered entries label_character_exact
  rowVec_rowOf masks_mem produce catalogue_lengths)
open NativeBinarySelection (rowVec)
open NativeBinaryNullspace (rowFunctional)
open Papers.LowTotalDegree.Tuple (nativeLayoutFieldBudget)
open Matrix
open scoped BigOperators

noncomputable section

def numericAnswer {I : Type} {d n : ℕ} (e : Fin d ≃ I)
    (H : Binary n →ₗ[ZMod 2] Bits I) :
    Binary n →ₗ[ZMod 2] Binary d :=
  (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toLinearMap.comp H

theorem label_maskWire {I : Type} [Fintype I] {d n : ℕ} (e : Fin d ≃ I)
    (H : Binary n →ₗ[ZMod 2] Bits I) (budget : ℕ) (side : Bool) (q : ℕ)
    (p : Bits I) :
    rowVec n (label ((budget,d,side,q,honestRows (numericAnswer e H)),maskWire e p)) =
      pulledMask H p := by
  classical
  have h := label_character_exact (numericAnswer e H) budget side q
    (maskWire e p) (maskWire_length e p)
  simp only [maskWire,rowVec_rowOf] at h
  funext i
  have he := DFunLike.congr_fun h (Pi.single i 1)
  change (rowVec n (label ((budget,d,side,q,honestRows (numericAnswer e H)),maskWire e p))) ⬝ᵥ
      Pi.single i 1 = (p ∘ e) ⬝ᵥ (H (Pi.single i 1) ∘ e) at he
  rw [dotProduct_single,mul_one] at he
  change _ = H (Pi.single i 1) ⬝ᵥ p
  rw [he]
  exact (e.sum_comp (fun x => p x * H (Pi.single i 1) x)).trans (dotProduct_comm _ _)

variable {F R : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {k m s n : ℕ} {V : Views k R} (C : Chart F s V)
variable (aCode : AQuestion F k m s R ↪ ℕ) (bCode : BobQuestion F k m s ↪ ℕ)
variable (g : Binary n →ₗ[ZMod 2] Word k) (hg : ∀ x r, restrict V r (g x) ∈ V.legal r)
variable (A : AliceQuestion F k m s → Word k →ₗ[ZMod 2] Coefficients F s)
variable (B : BobFieldQuestion F k m s → Word k →ₗ[ZMod 2] F)

def leftQuestionRows (a : AQuestion F k m s R) (budget : ℕ) : Question :=
  (budget,leftWidth C a,false,aCode a,honestRows (numericAnswer (leftIndex C a) (honestLeft C g hg A a)))

def rightQuestionRows (b : BobQuestion F k m s) (budget : ℕ) : Question :=
  (budget,rightWidth C b,true,bCode b,honestRows (numericAnswer (rightIndex C b) (honestRight C g B b)))

def actualQuestionRows (q : Question) : Prop :=
  (∃ a budget, q = leftQuestionRows C aCode g hg A a budget) ∨
    (∃ b budget, q = rightQuestionRows C bCode g B b budget)

theorem entry_label_readout (q : Question) (hq : actualQuestionRows C aCode bCode g hg A B q)
    (hAdmit : 2^q.2.1 ≤ nativeLayoutFieldBudget q.1) (z : Entry) (hz : z ∈ entries q) :
    ∃ t : Named C m, nameWire C aCode bCode t = z.1 ∧
      rowVec n z.2 = labelOf C g hg A B t := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  have hm := (masks_mem q hAdmit p).mp hp
  rcases hq with ⟨a,budget,rfl⟩ | ⟨b,budget,rfl⟩
  · obtain ⟨mask,hm'⟩ := maskWire_has_preimage (leftIndex C a) p hm.1 hm.2
    refine ⟨leftTag C a mask, congrArg (fun p => (false,aCode a,p)) hm',?_⟩
    have h := label_maskWire (leftIndex C a) (honestLeft C g hg A a) budget false (aCode a) mask.val
    rw [hm'] at h
    exact h
  · obtain ⟨mask,hm'⟩ := maskWire_has_preimage (rightIndex C b) p hm.1 hm.2
    refine ⟨rightTag C b mask, congrArg (fun p => (true,bCode b,p)) hm',?_⟩
    have h := label_maskWire (rightIndex C b) (honestRight C g B b) budget true (bCode b) mask.val
    rw [hm'] at h
    exact h

theorem ordered_entry_readout (qs : List Question)
    (hRows : ∀ q ∈ qs, actualQuestionRows C aCode bCode g hg A B q)
    (hAdmit : ∀ q ∈ qs, 2^q.2.1 ≤ nativeLayoutFieldBudget q.1)
    (z : Entry) (hz : z ∈ ordered qs) :
    ∃ t : Named C m, nameWire C aCode bCode t = z.1 ∧
      rowVec n z.2 = labelOf C g hg A B t := by
  obtain ⟨q,hq,hz'⟩ := List.mem_flatMap.mp hz
  exact entry_label_readout C aCode bCode g hg A B q (hRows q hq) (hAdmit q hq) z hz'

/-- The concrete ordinal readout uses precisely the producer's label
table and catalogue, including its order. -/
structure CatalogueReadout (qs : List Question) where
  incl : Fin ((produce (n,qs)).2.2.length) ↪ Named C m
  name_at : ∀ i, nameWire C aCode bCode (incl i) =
    (produce (n,qs)).1.get (i.cast (catalogue_lengths (n,qs)).symm)
  label_at : ∀ i, labels (produce (n,qs)).2 i = labelOf C g hg A B (incl i)

def catalogueReadout (qs : List Question) (hN : (produce (n,qs)).1.Nodup)
    (hRows : ∀ q ∈ qs, actualQuestionRows C aCode bCode g hg A B q)
    (hAdmit : ∀ q ∈ qs, 2^q.2.1 ≤ nativeLayoutFieldBudget q.1) :
    CatalogueReadout C aCode bCode g hg A B qs := by
  let cat := (produce (n,qs)).1
  let e := nameEmbedding C aCode bCode
  have hC (a : Name) (ha : a ∈ cat) : a ∈ Set.range e := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,h,_⟩ := ordered_entry_readout C aCode bCode g hg A B qs hRows hAdmit z hz
    exact ⟨t,h⟩
  let j := catalogueEmbedding cat hN e hC
  let c := finCongr (catalogue_lengths (n,qs)).symm
  let J := c.toEmbedding.trans j
  have hName (i : Fin ((produce (n,qs)).2.2.length)) :
      nameWire C aCode bCode (J i) = cat.get (c i) :=
    catalogueEmbedding_key cat hN e hC (c i)
  refine ⟨J,hName,?_⟩
  intro i
  let o := ordered qs
  have hlen : (produce (n,qs)).2.2.length = o.length := by simp [produce,o]
  let d := i.cast hlen
  let z := o.get d
  obtain ⟨t,ht,hl⟩ := ordered_entry_readout C aCode bCode g hg A B qs hRows hAdmit z (List.get_mem o d)
  have he : nameWire C aCode bCode (J i) = nameWire C aCode bCode t := by
    rw [hName,ht]
    simp only [cat,produce,List.get_eq_getElem,List.getElem_map]
    rfl
  have he' := nameWire_injective C aCode bCode he
  rw [he']
  have hi : i.val < ((ordered qs).map Prod.snd).length := i.isLt
  change rowVec n (((ordered qs).map Prod.snd)[i.val]'hi) = _
  rw [List.getElem_map]
  exact hl

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.label_maskWire
#print axioms HaltingLCS.NativeGeneralComparison.catalogueReadout


/- Source: NativeGeneralComparisonRuntimeReadout.lean -/

/-! Encode the active ordinal word exactly as the real packet emitter,
and lift equal raw-word expectations back to the typed word PMF. -/
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted
open CVYFullWordWalk (Word)
open NativeCodeScopedTags (Catalogue identifyWord)
open NativeCodeFourierWords (Name Mask Controls letter fourierWord)
open NativeCodeFourierTickets (Ticket Packet forTable forPacket packDraw pulledControls)
open NativeCodeExtras (Input original)
open NativeCVYOccurrenceLaw (expectation mass)
open NativeOccurrenceMeasure (emitLaw emitLaw_exact)
open NativeRootMassArithmetic (value)
open scoped BigOperators

noncomputable section

variable {Γ : Type} (c : Catalogue) (E : Input) (hLen : E.2.length = c.length)

def codeOrdinalWord (d : Fin c.length) (w : Word Name) : Word (Fin E.2.length) :=
  renameWord (Fin.cast hLen.symm) (activeCatalogueWord c d w)

theorem codeOrdinalWord_length (d : Fin c.length) (w : Word Name) :
    (codeOrdinalWord c E hLen d w).length = w.length := by
  simp [codeOrdinalWord,activeCatalogueWord,renameWord]

theorem codeOrdinalWord_wires (d : Fin c.length) (w : Word Name)
    (hw : ∀ a ∈ w, a.1 ∈ c)
    (e : Γ ↪ Name) (j : Fin E.2.length ↪ Γ)
    (hJ : ∀ i, e (j i) = c.get (i.cast hLen)) :
    renameWord e (renameWord j (codeOrdinalWord c E hLen d w)) = w := by
  simp only [codeOrdinalWord,activeCatalogueWord,renameWord,List.map_map]
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply,hJ,Fin.cast_cast,Fin.cast_eq_self,
    activeOrdinal_get c d a.1 (hw a ha),id_eq]

theorem codeOrdinalWord_identify (d : Fin c.length) (w : Word Name)
    (hw : ∀ a ∈ w, a.1 ∈ c) :
    renameWord (fun i : Fin E.2.length => original i.val) (codeOrdinalWord c E hLen d w) =
      identifyWord (c,w) := by
  rw [← activeCatalogueWord_identify c d w hw]
  simp only [codeOrdinalWord,renameWord,List.map_map,Function.comp_def,Fin.val_cast]

def designatedOrdinal (e : Γ ↪ Name) (a : Γ) (ha : e a ∈ c) :
    Fin E.2.length :=
  (activeOrdinal c (List.mem_iff_get.mp ha).choose (e a)).cast hLen.symm

theorem designatedOrdinal_exact (e : Γ ↪ Name) (j : Fin E.2.length ↪ Γ)
    (hJ : ∀ i, e (j i) = c.get (i.cast hLen)) (a : Γ) (ha : e a ∈ c) :
    j (designatedOrdinal c E hLen e a ha) = a := by
  apply e.injective
  rw [hJ]
  simp only [designatedOrdinal,Fin.cast_cast,Fin.cast_eq_self]
  exact activeOrdinal_get c _ (e a) ha

theorem renameWord_inj {A B : Type} (e : A ↪ B) :
    Function.Injective (renameWord e) := by
  apply List.map_injective_iff.mpr
  intro a b h
  exact Prod.ext (e.injective (congrArg (fun x : B × Bool => x.1) h))
    (congrArg (fun x : B × Bool => x.2) h)

variable (ls : List Ticket)
variable (hTotal : (ls.map (fun a => mass a.2)).sum = 1)

theorem ticket_mass_nonneg (a : Ticket) : 0 ≤ mass a.2 := by unfold mass; positivity

def ticketLaw : PMF (Fin ls.length) :=
  emitLaw ls (fun a => mass a.2) (fun a _ => ticket_mass_nonneg a) hTotal

theorem ticketLaw_rational : HasRationalMass (ticketLaw ls hTotal) := by
  intro i
  let frac := (ls.get i).2
  refine ⟨⟨value frac,by unfold value; positivity⟩,?_⟩
  rw [ticketLaw,emitLaw,PMF.ofFintype_apply]
  congr 1
  change (frac.1 : ℝ) / frac.2 = ((((frac.1 : ℚ) / frac.2) : ℚ) : ℝ)
  simp only [Rat.cast_div,Rat.cast_natCast]

private theorem rawLetter_length (side : Bool) (q : ℕ) (m : Mask) (sgn : Bool) :
    (letter side q m sgn).length ≤ 1 := by
  unfold letter
  split <;> simp

private theorem rawFourier_length (x : Controls) : (NativeCodeFourierWords.fourierWord x).length ≤ 4 := by
  rcases x with ⟨⟨a,b⟩,⟨l,t⟩,⟨r,u⟩⟩
  have h₁ := rawLetter_length false a (t.zipWith Bool.xor l) true
  have h₂ := rawLetter_length false a t false
  have h₃ := rawLetter_length true b u true
  have h₄ := rawLetter_length true b (u.zipWith Bool.xor r) false
  simp only [NativeCodeFourierWords.fourierWord,List.length_append]
  omega

theorem emitted_fourier_length (ps : List Packet) (a : Ticket) (ha : a ∈ forTable ps) :
    a.1.length ≤ 4 := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp ha
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hp
  exact rawFourier_length (pulledControls (p,d))

theorem active_tickets_pushforward {T : Type} [Fintype T]
    (q : PMF T) (full : T → Word Γ)
    (e : Γ ↪ Name) (j : Fin E.2.length ↪ Γ) (d : Fin c.length)
    (hJ : ∀ i, e (j i) = c.get (i.cast hLen))
    (hCover : ∀ z ∈ ls, ∀ a ∈ z.1, a.1 ∈ c)
    (hCosts : ∀ f : Word Name → ℝ,
      expectation ls f = bitRealExpect q (fun t => f (renameWord e (full t)))) :
    ((ticketLaw ls hTotal).map (fun i => codeOrdinalWord c E hLen d (ls.get i).1)).map
      (renameWord j) = q.map full := by
  apply mapped_word_law_of_expect
  intro cost
  obtain ⟨decode,hDecode⟩ := (renameWord_inj e).hasLeftInverse
  let rawCost := cost ∘ decode
  have hOne : bitRealExpect (ticketLaw ls hTotal)
      (fun i => cost (renameWord j (codeOrdinalWord c E hLen d (ls.get i).1))) =
      expectation ls rawCost := by
    have h := emitLaw_exact ls (fun x => mass x.2) (fun x => x.1) rawCost
      (fun a _ => ticket_mass_nonneg a) hTotal
    refine Eq.trans ?_ (by simpa only [ticketLaw,expectation] using h)
    apply congrArg (bitRealExpect (ticketLaw ls hTotal))
    funext i
    have hw := codeOrdinalWord_wires c E hLen d (ls.get i).1
      (hCover _ (List.get_mem ls i)) e j hJ
    change cost _ = cost (decode (ls.get i).1)
    exact congrArg cost ((hDecode _).symm.trans (congrArg decode hw))
  rw [hOne,hCosts]
  change bitRealExpect q (fun t => cost (decode (renameWord e (full t)))) = _
  apply congrArg (bitRealExpect q)
  funext t
  exact congrArg cost (hDecode (full t))

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.codeOrdinalWord_identify
#print axioms HaltingLCS.NativeGeneralComparison.ticketLaw_rational
#print axioms HaltingLCS.NativeGeneralComparison.active_tickets_pushforward
#print axioms HaltingLCS.NativeGeneralComparison.designatedOrdinal_exact
