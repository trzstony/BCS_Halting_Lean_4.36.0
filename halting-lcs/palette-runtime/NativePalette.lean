import NativeWindowEnumeration
import NativeLocalRule

/-! Exact finite alphabet numbering by the provided list order, followed by
native six-window enumeration and the native separator rule. -/

namespace HaltingLCS.NativePalette

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeLocalRule HaltingLCS.NativeWindowEnumeration

abbrev Input := Env × List Site
def encIn : Input ↪ List Bool := encPair encEnv (encList encSite)
def encIndexedSite : (Site × ℕ) ↪ List Bool := encPair encSite encUnary

def missingSite : Site := (false, false, (false, 0, 0), absent)

def getSite (t : List Site × ℕ) : Site :=
  ((t.1.zipIdx.find? (fun p => decide (p.2 = t.2))).getD (missingSite, 0)).1

theorem getSite_polytime :
    ComputableInPolyTime getSite (encPair (encList encSite) encNat) encSite := by
  let et := encPair (encList encSite) encNat
  let e := encPair et encIndexedSite
  have hi : ComputableInPolyTime (fun p : (List Site × ℕ) × (Site × ℕ) => p.1.2)
      e encNat := (fst et encIndexedSite).snd'
  have hj : ComputableInPolyTime (fun p : (List Site × ℕ) × (Site × ℕ) => p.2.2)
      e encNat := unary_to_binary.comp (snd et encIndexedSite).snd'
  have hn := (zipIdx encSite).comp (fst (encList encSite) encNat)
  exact (optionGetDWithInput (findWithInput hn (decide_eq' hj hi)) (const (missingSite, 0))).fst'

def labels (x : Input) : List ℕ := x.2.zipIdx.map Prod.snd

theorem labels_polytime : ComputableInPolyTime labels encIn (encList encNat) :=
  (map (unary_to_binary.comp (snd encSite encUnary))).comp
    ((zipIdx encSite).comp (snd encEnv (encList encSite)))

def ok (x : Input) (p : Patch ℕ) : Bool :=
  verify (x.1, getSite (x.2, p.1.1), getSite (x.2, p.1.2.1),
    getSite (x.2, p.1.2.2), getSite (x.2, p.2.2.1))

def marked (x : Input) (i : ℕ) : Bool :=
  (getSite (x.2, i)).1 && (getSite (x.2, i)).2.1

theorem ok_polytime :
    ComputableInPolyTime (fun p : Input × Patch ℕ => ok p.1 p.2)
      (encPair encIn (encPatch encNat)) encBool := by
  let e := encPair encIn (encPatch encNat)
  let a := fst encIn (encPatch encNat)
  let b := snd encIn (encPatch encNat)
  have atSite {f : Input × Patch ℕ → ℕ} (h : ComputableInPolyTime f e encNat) :=
    getSite_polytime.comp (a.snd'.prod h)
  exact verify_polytime.comp (a.fst'.prod ((atSite b.fst'.fst').prod
    ((atSite b.fst'.snd'.fst').prod
      ((atSite b.fst'.snd'.snd').prod (atSite b.snd'.snd'.fst')))))

theorem marked_polytime :
    ComputableInPolyTime (fun p : Input × ℕ => marked p.1 p.2)
      (encPair encIn encNat) encBool := by
  let h := getSite_polytime.comp ((fst encIn encNat).snd'.prod (snd encIn encNat))
  exact bool_and' h.fst' h.snd'.fst'

def palette (x : Input) : List TileRow := markedPalette labels ok marked x

theorem palette_polytime : ComputableInPolyTime palette encIn (encList encTileRow) :=
  markedPalette_polytime labels_polytime ok_polytime marked_polytime

theorem getSite_eq (a : List Site) (i : Fin a.length) : getSite (a, i.val) = a.get i := by
  have hex : (a.get i, i.val) ∈ a.zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_eq_getElem i.isLt]
    rfl
  have hh : (a.zipIdx.find? (fun p => decide (p.2 = i.val))).isSome = true :=
    List.find?_isSome.mpr ⟨_, hex, by simp⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hh
  have he := List.find?_some hp
  have hm := List.mem_of_find?_eq_some hp
  have hp' : p.2 = i.val := of_decide_eq_true he
  have helem := List.mk_mem_zipIdx_iff_getElem?.mp hm
  rw [hp', List.getElem?_eq_getElem i.isLt] at helem
  simpa [getSite, hp] using (Option.some.inj helem).symm

theorem labels_eq (x : Input) : labels x = (List.finRange x.2.length).map Fin.val := by
  apply List.ext_getElem (by simp [labels])
  intro i hi hi'
  simp [labels]

theorem palette_agree (env : Env) (a : List Site) (valid : WangPatchCompiler.Patch a.length → Bool)
    (h : ∀ p, verify (env, a.get p.1.1, a.get p.1.2.1, a.get p.1.2.2, a.get p.2.2.1) = valid p) :
    palette (env, a) = (WangPatchCompiler.allowed valid).map fun p =>
      ((WangPatchCompiler.tile p).toTuple, (a.get p.1.2.1).1 && (a.get p.1.2.1).2.1) := by
  unfold palette
  have he : markedPalette labels ok marked (env, a) =
      markedPalette (fun _ => (List.finRange a.length).map Fin.val) ok marked (env, a) := by
    simp only [markedPalette, labels_eq]
  rw [he, markedPalette_agree (env, a) a.length ok marked valid]
  · simp only [marked, getSite_eq]
  · intro p
    simpa only [ok, mapPatch, getSite_eq] using h p

end HaltingLCS.NativePalette

#print axioms HaltingLCS.NativePalette.palette_polytime
#print axioms HaltingLCS.NativePalette.palette_agree
