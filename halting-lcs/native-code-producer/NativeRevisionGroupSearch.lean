
import NativeRevisionGroupTypedPromise
import Papers.LowTotalDegree.BCSHalting.HaltingMarkerRepresentation
import Mathlib.Computability.RE
import Mathlib.Tactic

/-! A primitive-recursive certificate checker for finite permutation actions.
The number of generators and the permutation degree are both part of the input. -/

namespace HaltingLCS.NativeRevisionGroupSplit.Search

open Primrec Papers.LowTotalDegree.BCSHalting

abbrev Table := List (List ℕ × List ℕ)
abbrev InstanceCode := ℕ × (List (List (ℕ × Bool)) × List (ℕ × Bool))
abbrev Cert := ℕ × Table

def act (t : Table) (l : ℕ × Bool) (x : ℕ) : ℕ :=
  let p := t.getD l.1 ([], [])
  (if l.2 then p.2 else p.1).getD x x

def applyWord (t : Table) (w : List (ℕ × Bool)) (x : ℕ) : ℕ :=
  w.foldr (act t) x

def goodPoint (n : ℕ) (t : Table) (i x : ℕ) : Bool :=
  let p := act t (i, false) x
  let q := act t (i, true) x
  decide (p < n) && decide (q < n) &&
    decide (act t (i, true) p = x) && decide (act t (i, false) q = x)

def allPoints (n : ℕ) (t : Table) (i : ℕ) : Bool :=
  (List.range n).all fun x => goodPoint n t i x

def goodGenerators (k n : ℕ) (t : Table) : Bool :=
  (List.range k).all (allPoints n t)

def checkFixes (n : ℕ) (t : Table) (w : List (ℕ × Bool)) : Bool :=
  (List.range n).all fun x => decide (applyWord t w x = x)

def legalWord (k : ℕ) (w : List (ℕ × Bool)) : Bool :=
  w.all fun l => decide (l.1 < k)

def check (a : InstanceCode) (p : Cert) : Bool :=
  let (k, L, w) := a
  let (n, t) := p
  goodGenerators k n t && legalWord k w &&
    (L.all fun r => legalWord k r && checkFixes n t r) &&
    !(checkFixes n t w)

private theorem act_rec : Primrec fun a : Table × (ℕ × Bool) × ℕ => act a.1 a.2.1 a.2.2 := by
  have hp : Primrec fun a : Table × (ℕ × Bool) × ℕ => a.1.getD a.2.1.1 ([], []) :=
    (list_getD ([], [])).comp fst (fst.comp (fst.comp snd))
  have hs : Primrec fun a : Table × (ℕ × Bool) × ℕ =>
      if a.2.1.2 then (a.1.getD a.2.1.1 ([], [])).2 else (a.1.getD a.2.1.1 ([], [])).1 :=
    (Primrec.cond (snd.comp (fst.comp snd)) (snd.comp hp) (fst.comp hp)).of_eq (by
      intro a
      cases a.2.1.2 <;> rfl)
  have hg := list_getElem?.comp hs (snd.comp snd)
  exact (option_getD.comp hg (snd.comp snd)).of_eq (by intro a; simp [act, List.getD])

private theorem applyWord_rec :
    Primrec fun a : Table × List (ℕ × Bool) × ℕ => applyWord a.1 a.2.1 a.2.2 :=
  list_foldr (fst.comp snd) (snd.comp snd)
    ((act_rec.comp ((fst.comp fst).pair snd)).to₂)

private theorem goodPoint_rec :
    Primrec fun a : ((ℕ × Table) × ℕ) × ℕ =>
      goodPoint a.1.1.1 a.1.1.2 a.1.2 a.2 := by
  let A := ((ℕ × Table) × ℕ) × ℕ
  have ht : Primrec fun a : A => a.1.1.2 := snd.comp (fst.comp fst)
  have hn : Primrec fun a : A => a.1.1.1 := fst.comp (fst.comp fst)
  have hi : Primrec fun a : A => a.1.2 := snd.comp fst
  have hx : Primrec fun a : A => a.2 := snd
  have hp := act_rec.comp (ht.pair ((hi.pair (const false)).pair hx))
  have hq := act_rec.comp (ht.pair ((hi.pair (const true)).pair hx))
  have hp' := act_rec.comp (ht.pair ((hi.pair (const true)).pair hp))
  have hq' := act_rec.comp (ht.pair ((hi.pair (const false)).pair hq))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (nat_lt.comp hp hn).decide (nat_lt.comp hq hn).decide)
    (Primrec.eq.comp hp' hx).decide) (Primrec.eq.comp hq' hx).decide

private theorem allPoints_rec :
    Primrec fun a : (ℕ × Table) × ℕ => allPoints a.1.1 a.1.2 a.2 :=
  list_all (list_range.comp (fst.comp fst)) goodPoint_rec.to₂

private theorem goodGenerators_rec :
    Primrec fun a : ℕ × ℕ × Table => goodGenerators a.1 a.2.1 a.2.2 := by
  have hp : Primrec₂ fun (a : ℕ × ℕ × Table) i => allPoints a.2.1 a.2.2 i :=
    (allPoints_rec.comp ((snd.comp fst).pair snd)).to₂
  exact list_all (list_range.comp fst) hp

private theorem checkFixes_rec :
    Primrec fun a : ℕ × Table × List (ℕ × Bool) => checkFixes a.1 a.2.1 a.2.2 := by
  let B := (ℕ × Table × List (ℕ × Bool)) × ℕ
  have ht : Primrec fun a : B => a.1.2.1 := fst.comp (snd.comp fst)
  have hw : Primrec fun a : B => a.1.2.2 := snd.comp (snd.comp fst)
  have hf : Primrec fun a : B => applyWord a.1.2.1 a.1.2.2 a.2 :=
    applyWord_rec.comp (ht.pair (hw.pair snd))
  have h : Primrec fun a : B => decide (applyWord a.1.2.1 a.1.2.2 a.2 = a.2) :=
    (Primrec.eq.comp hf snd).decide
  exact list_all (list_range.comp fst) h.to₂

private theorem legalWord_rec :
    Primrec₂ (legalWord) :=
  (list_all snd ((nat_lt.comp (fst.comp snd) (fst.comp fst)).decide.to₂)).to₂

private abbrev CheckInput := InstanceCode × Cert
private abbrev Relator := List (ℕ × Bool)

private theorem check_generator_branch_rec :
    Primrec fun a : CheckInput => goodGenerators a.1.1 a.2.1 a.2.2 :=
  goodGenerators_rec.comp ((fst.comp fst).pair snd)

private theorem check_marker_branch_rec :
    Primrec fun a : CheckInput => legalWord a.1.1 a.1.2.2 :=
  legalWord_rec.comp (fst.comp fst) (snd.comp (snd.comp fst))

private theorem check_move_branch_rec :
    Primrec fun a : CheckInput => !checkFixes a.2.1 a.2.2 a.1.2.2 := by
  have hn : Primrec fun a : CheckInput => a.2.1 := fst.comp snd
  have ht : Primrec fun a : CheckInput => a.2.2 := snd.comp snd
  have hw : Primrec fun a : CheckInput => a.1.2.2 := snd.comp (snd.comp fst)
  exact Primrec.not.comp (checkFixes_rec.comp (hn.pair (ht.pair hw)))

private theorem single_relator_check_rec :
    Primrec fun a : CheckInput × Relator =>
      legalWord a.1.1.1 a.2 && checkFixes a.1.2.1 a.1.2.2 a.2 := by
  have hl : Primrec fun a : CheckInput × Relator => legalWord a.1.1.1 a.2 :=
    legalWord_rec.comp (fst.comp (fst.comp fst)) snd
  have hn : Primrec fun a : CheckInput × Relator => a.1.2.1 := fst.comp (snd.comp fst)
  have ht : Primrec fun a : CheckInput × Relator => a.1.2.2 := snd.comp (snd.comp fst)
  have hf : Primrec fun a : CheckInput × Relator => checkFixes a.1.2.1 a.1.2.2 a.2 :=
    checkFixes_rec.comp (hn.pair (ht.pair snd))
  exact Primrec.and.comp hl hf

private theorem check_relators_branch_rec :
    Primrec fun a : CheckInput =>
      a.1.2.1.all fun r => legalWord a.1.1 r && checkFixes a.2.1 a.2.2 r :=
  list_all (fst.comp (snd.comp fst)) single_relator_check_rec.to₂

theorem check_rec : Primrec₂ check := by
  have h₁ : Primrec fun a : CheckInput =>
      goodGenerators a.1.1 a.2.1 a.2.2 && legalWord a.1.1 a.1.2.2 :=
    Primrec.and.comp check_generator_branch_rec check_marker_branch_rec
  have h₂ : Primrec fun a : CheckInput =>
      (goodGenerators a.1.1 a.2.1 a.2.2 && legalWord a.1.1 a.1.2.2) &&
        (a.1.2.1.all fun r => legalWord a.1.1 r && checkFixes a.2.1 a.2.2 r) :=
    Primrec.and.comp h₁ check_relators_branch_rec
  exact (Primrec.and.comp h₂ check_move_branch_rec).to₂

theorem re_checked_certificate : REPred fun a : InstanceCode => ∃ p : Cert, check a p = true := by
  let query (a : InstanceCode × ℕ) := check a.1 (Denumerable.ofNat Cert a.2)
  have hquery : Primrec query := check_rec.comp fst ((Primrec.ofNat Cert).comp snd)
  have hpart : Partrec fun a : InstanceCode => Nat.rfind fun n => Part.some (query (a, n)) :=
    Partrec.rfind (p := fun a n => Part.some (query (a, n))) hquery.to_comp.partrec
  refine hpart.dom_re.of_eq fun a => ?_
  refine (Nat.rfind_dom' (p := fun n => Part.some (query (a, n)))).trans ?_
  constructor
  · rintro ⟨j, hj, -⟩
    exact ⟨Denumerable.ofNat Cert j, (Part.mem_some_iff.mp hj).symm⟩
  · rintro ⟨p, hp⟩
    refine ⟨Encodable.encode p, ?_, fun _ => by simp⟩
    rw [Part.mem_some_iff]
    change true = check a (Denumerable.ofNat Cert (Encodable.encode p))
    rw [Denumerable.ofNat_encode, hp]


/-! The prior certificate search is retained verbatim except its evaluation
and finite-quotient interoperation now uses the checked explicit wire split. -/
private theorem quotient_evaluates {I Q : Type} [Group Q] (L : List (Word I))
    (φ : PresentedGroup (relators L) →* Q) (w : Word I) :
    ev (fun i => φ (PresentedGroup.of i)) w = φ (mark L w) :=
  (ev_hom (φ.comp (PresentedGroup.mk (relators L))) FreeGroup.of w).symm

private theorem good_at {k n : ℕ} {t : Table} (h : goodGenerators k n t = true)
    (i : Fin k) (x : Fin n) :
    act t (i, false) x < n ∧ act t (i, true) x < n ∧
      act t (i, true) (act t (i, false) x) = x ∧
        act t (i, false) (act t (i, true) x) = x := by
  simp only [goodGenerators, allPoints, List.all_eq_true, List.mem_range] at h
  have hx := h i i.isLt x x.isLt
  simp only [goodPoint, Bool.and_eq_true, decide_eq_true_eq] at hx
  exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩

private def permutation {k n : ℕ} {t : Table} (h : goodGenerators k n t = true)
    (i : Fin k) : Equiv.Perm (Fin n) where
  toFun x := ⟨act t (i, false) x, (good_at h i x).1⟩
  invFun x := ⟨act t (i, true) x, (good_at h i x).2.1⟩
  left_inv x := Fin.ext (good_at h i x).2.2.1
  right_inv x := Fin.ext (good_at h i x).2.2.2

def encodeWord {k : ℕ} (w : Word (Fin k)) : List (ℕ × Bool) :=
  w.map fun l => (l.1.val, l.2)

private theorem valid_encodeWord {k : ℕ} (w : Word (Fin k)) :
    legalWord k (encodeWord w) = true := by
  simp only [legalWord, List.all_eq_true, encodeWord, List.mem_map, decide_eq_true_eq]
  rintro _ ⟨l, _, rfl⟩
  exact l.1.isLt

private theorem eval_act {k n : ℕ} {t : Table} {f : Fin k → Equiv.Perm (Fin n)}
    (hf : ∀ (i : Fin k) (b : Bool) (x : Fin n),
      act t (i, b) x = ((if b then (f i)⁻¹ else f i) x).val)
    (w : Word (Fin k)) (x : Fin n) :
    applyWord t (encodeWord w) x = (ev f w x).val := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨i,b⟩ := z
    change act t (i,b) (applyWord t (encodeWord w) x) = _
    rw [ih, hf, ev, letter, Equiv.Perm.mul_apply]

private theorem fixes_iff {k n : ℕ} {t : Table} {f : Fin k → Equiv.Perm (Fin n)}
    (hf : ∀ (i : Fin k) (b : Bool) (x : Fin n),
      act t (i, b) x = ((if b then (f i)⁻¹ else f i) x).val)
    (w : Word (Fin k)) :
    checkFixes n t (encodeWord w) = true ↔ ev f w = 1 := by
  simp only [checkFixes, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    apply Equiv.ext
    intro x
    exact Fin.ext ((eval_act hf w x).symm.trans (h x x.isLt))
  · intro h x hx
    simpa only [h, Equiv.Perm.one_apply] using eval_act hf w ⟨x, hx⟩

private def ofPermutation {k n : ℕ} (f : Fin k → Equiv.Perm (Fin n)) : Table :=
  List.ofFn fun i => (List.ofFn fun x => (f i x).val, List.ofFn fun x => ((f i)⁻¹ x).val)

private theorem ofPermutation_exact {k n : ℕ} (f : Fin k → Equiv.Perm (Fin n))
    (i : Fin k) (b : Bool) (x : Fin n) :
    act (ofPermutation f) (i, b) x = ((if b then (f i)⁻¹ else f i) x).val := by
  have hi : i.val < (ofPermutation f).length := by simp [ofPermutation]
  have hx₁ : x.val < (List.ofFn fun y => (f i y).val).length := by simp
  have hx₂ : x.val < (List.ofFn fun y => ((f i)⁻¹ y).val).length := by simp
  let g (j : Fin k) := (List.ofFn fun y => (f j y).val, List.ofFn fun y => ((f j)⁻¹ y).val)
  have hi' : i.val < (List.ofFn g).length := by simp
  have hg' : (List.ofFn g)[i.val]'hi' = g i := by simp
  have hg : (ofPermutation f)[i.val]'hi = g i := hg'
  unfold act
  rw [List.getD_eq_getElem _ _ hi, hg]
  dsimp only [g]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem _ _ hx₁, List.getElem_ofFn]
  · simp only [↓reduceIte, List.getD_eq_getElem _ _ hx₂, List.getElem_ofFn]

private theorem ofPermutation_good {k n : ℕ} (f : Fin k → Equiv.Perm (Fin n)) :
    goodGenerators k n (ofPermutation f) = true := by
  simp only [goodGenerators, allPoints, List.all_eq_true, List.mem_range]
  intro i hi x hx
  let a : Fin k := ⟨i,hi⟩
  let z : Fin n := ⟨x,hx⟩
  have h₁ := ofPermutation_exact f a false z
  have h₂ := ofPermutation_exact f a true z
  change act (ofPermutation f) (a, false) z = (f a z).val at h₁
  change act (ofPermutation f) (a, true) z = ((f a)⁻¹ z).val at h₂
  change goodPoint n (ofPermutation f) a z = true
  simp only [goodPoint, h₁, h₂, Bool.and_eq_true, decide_eq_true_eq]
  have h₃ := ofPermutation_exact f a true (f a z)
  have h₄ := ofPermutation_exact f a false ((f a)⁻¹ z)
  simp only [↓reduceIte, Bool.false_eq_true, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply] at h₃ h₄
  exact ⟨⟨⟨(f a z).isLt, ((f a)⁻¹ z).isLt⟩, h₃⟩, h₄⟩

/-- For every arity simultaneously, the checked certificate is precisely
a finite quotient detecting the distinguished word. -/
theorem check_exists_iff {k : ℕ} (L : List (Word (Fin k)))
    (w : Word (Fin k)) :
    (∃ p, check (k, L.map encodeWord, encodeWord w) p = true) ↔ finiteQuotient L w := by
  constructor
  · rintro ⟨⟨n,t⟩, hc⟩
    simp only [check, Bool.and_eq_true] at hc
    let f := permutation hc.1.1.1
    have hf (i : Fin k) (b : Bool) (x : Fin n) :
        act t (i, b) x = ((if b then (f i)⁻¹ else f i) x).val := by cases b <;> rfl
    apply assignment_quotient L w f
    · intro r hr
      have hp := List.all_eq_true.mp hc.1.2 _ (List.mem_map_of_mem hr)
      simp only [Bool.and_eq_true] at hp
      exact (fixes_iff hf r).1 hp.2
    · intro hp
      have he := (fixes_iff hf w).2 hp
      simp [he] at hc
  · rintro ⟨Q,hG,hF,φ,_,hφ⟩
    let := hG
    let := hF
    let := Fintype.ofFinite Q
    let e := Fintype.equivFin Q
    let ρ := e.permCongrHom.toMonoidHom.comp (HaltingMarkerRepresentation.leftRegular.comp φ)
    let f : Fin k → Equiv.Perm (Fin (Fintype.card Q)) := fun i => ρ (PresentedGroup.of i)
    refine ⟨⟨Fintype.card Q, ofPermutation f⟩, ?_⟩
    simp only [check, Bool.and_eq_true]
    refine ⟨⟨⟨ofPermutation_good f, valid_encodeWord w⟩, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, List.mem_map]
      rintro _ ⟨r,hr,rfl⟩
      simp only [Bool.and_eq_true]
      refine ⟨valid_encodeWord r, (fixes_iff (ofPermutation_exact f) r).2 ?_⟩
      rw [quotient_evaluates L ρ, show mark L r = 1 from PresentedGroup.one_of_mem ⟨r,hr,rfl⟩,
        map_one]
    · cases he : checkFixes (Fintype.card Q) (ofPermutation f) (encodeWord w)
      · rfl
      · exfalso
        apply hφ
        have he' := (fixes_iff (ofPermutation_exact f) w).1 he
        change ev (fun i => ρ (PresentedGroup.of i)) w = 1 at he'
        rw [quotient_evaluates L ρ] at he'
        have hρ : ρ (mark L w) =
            e.permCongrHom (HaltingMarkerRepresentation.leftRegular (φ (mark L w))) := rfl
        rw [hρ] at he'
        have hq : HaltingMarkerRepresentation.leftRegular (φ (mark L w)) = 1 := by
          apply e.permCongrHom.injective
          simpa only [map_one] using he'
        have hx := congrArg (fun p : Equiv.Perm Q => p 1) hq
        change φ (mark L w) * 1 = 1 at hx
        simpa using hx


theorem encodeWord_rec (k : ℕ) : Primrec (encodeWord (k := k)) := by
  have he : Primrec (fun i : Fin k => i.val) := Primrec.encode
  exact list_map Primrec.id (((he.comp (fst.comp snd)).pair (snd.comp snd)).to₂)

def AcceptsRaw (p : Wire) : Prop := ∃ c : Cert, check p c = true

theorem acceptsRaw_re : REPred AcceptsRaw := re_checked_certificate

theorem accepts_typed {p : Wire} {k : ℕ} (h : TypedYes k p) : AcceptsRaw p := by
  obtain ⟨R,m,h,q⟩ := h
  have he : p = (p.1,R.map encodeWord,encodeWord m) := Prod.ext rfl h.1
  unfold AcceptsRaw
  rw [he]
  exact (check_exists_iff R m).mpr q

/-- On every valid code the semidecision accepts exactly when a finite
quotient separates the marker. Malformed inputs are irrelevant. -/
theorem accepts_iff_raw_quotient {p : Wire} {k : ℕ} (h : WireValid k p) :
    AcceptsRaw p ↔ finiteQuotient p.2.1 p.2.2 := by
  obtain ⟨R,m,hv⟩ := rawValid_typed h
  have he : p = (p.1,R.map encodeWord,encodeWord m) := Prod.ext rfl hv.1
  have hr : p.2.1 = R.map wordNat := congrArg Prod.fst hv.1
  have hm : p.2.2 = wordNat m := congrArg Prod.snd hv.1
  unfold AcceptsRaw
  rw [hr,hm]
  constructor
  · intro ha
    have hc : ∃ c : Cert, check (p.1,R.map encodeWord,encodeWord m) c = true := by
      rwa [← he]
    exact (fin_quotient_iff R m).mp ((check_exists_iff R m).mp hc)
  · intro hq
    have hc := (check_exists_iff R m).mpr ((fin_quotient_iff R m).mpr hq)
    rwa [← he] at hc

/-- A degree-n certificate gives an actual permutation assignment, and
conversely an actual degree-n assignment has a canonical certificate of
exactly k pairs of length-n lists, with entries smaller than n. -/
theorem bounded_permutation_encode {k n : ℕ} (R : List (Word (Fin k))) (m : Word (Fin k))
    (f : Fin k → Equiv.Perm (Fin n)) (hR : ∀ r ∈ R, ev f r = 1)
    (hm : ev f m ≠ 1) :
    ∃ t : Table, check (k,R.map encodeWord,encodeWord m) (n,t) = true ∧
      t.length = k ∧ ∀ p ∈ t, p.1.length = n ∧ p.2.length = n ∧
        (∀ j ∈ p.1, j < n) ∧ ∀ j ∈ p.2, j < n := by
  refine ⟨ofPermutation f, ?_, by simp [ofPermutation], ?_⟩
  · simp only [check, Bool.and_eq_true]
    refine ⟨⟨⟨ofPermutation_good f, valid_encodeWord m⟩, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, List.mem_map]
      rintro _ ⟨r,hr,rfl⟩
      simp only [Bool.and_eq_true]
      exact ⟨valid_encodeWord r,(fixes_iff (ofPermutation_exact f) r).2 (hR r hr)⟩
    · cases he : checkFixes n (ofPermutation f) (encodeWord m)
      · rfl
      · exact False.elim (hm ((fixes_iff (ofPermutation_exact f) m).1 he))
  · intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨by simp,by simp,?_,?_⟩
    · intro j hj
      obtain ⟨x,rfl⟩ := List.mem_ofFn.mp hj
      exact (f i x).isLt
    · intro j hj
      obtain ⟨x,rfl⟩ := List.mem_ofFn.mp hj
      exact ((f i)⁻¹ x).isLt

theorem bounded_permutation_decode {k n : ℕ} (R : List (Word (Fin k))) (m : Word (Fin k))
    (t : Table) (hc : check (k,R.map encodeWord,encodeWord m) (n,t) = true) :
    ∃ f : Fin k → Equiv.Perm (Fin n), (∀ r ∈ R, ev f r = 1) ∧ ev f m ≠ 1 := by
  simp only [check, Bool.and_eq_true] at hc
  let f := permutation hc.1.1.1
  have hf (i : Fin k) (b : Bool) (x : Fin n) :
      act t (i,b) x = ((if b then (f i)⁻¹ else f i) x).val := by cases b <;> rfl
  refine ⟨f,?_,?_⟩
  · intro r hr
    have hp := List.all_eq_true.mp hc.1.2 _ (List.mem_map_of_mem hr)
    simp only [Bool.and_eq_true] at hp
    exact (fixes_iff hf r).1 hp.2
  · intro hp
    have he := (fixes_iff hf m).2 hp
    simp [he] at hc

#print axioms bounded_permutation_encode
#print axioms bounded_permutation_decode

#print axioms acceptsRaw_re
#print axioms accepts_typed
#print axioms accepts_iff_raw_quotient
end HaltingLCS.NativeRevisionGroupSplit.Search
