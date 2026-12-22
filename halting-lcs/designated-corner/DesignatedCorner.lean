import Papers.LowTotalDegree.BCSHalting.TilingSemantics
import Mathlib.Tactic

/-! The designated-corner finite-image equivalence of Halting-LCS, §4.1.
The tile set and its designated labels are inputs. This does not construct
the local-window machine compiler or discharge the extractive work in §8. -/

namespace HaltingLCS.DesignatedCorner

open Papers.LowTotalDegree.BCSHalting
open Finset

universe u

/-- A positive-axis-periodic layout whose origin is designated. -/
def AxisMarked {I : Type u} (mark : Finset I) (H V : I → I → Prop) : Prop :=
  ∃ (f : ℤ → ℤ → I) (m n : ℕ), 0 < m ∧ 0 < n ∧
    (∀ x y, H (f x y) (f (x + 1) y)) ∧
    (∀ x y, V (f x y) (f x (y + 1))) ∧
    (∀ x y, f (x + (m : ℤ)) y = f x y) ∧
    (∀ x y, f x (y + (n : ℤ)) = f x y) ∧ f 0 0 ∈ mark

abbrev HMatch (T : Wang.TileSet) (i j : Fin T.length) :=
  Wang.WangTile.HMatches (T.get i) (T.get j)

abbrev VMatch (T : Wang.TileSet) (i j : Fin T.length) :=
  Wang.WangTile.VMatches (T.get i) (T.get j)

/-- The manuscript's geometric convention: two independent period vectors and
an occurrence of a designated tile at a site that need not be the origin. -/
def HasDesignatedPeriodicTiling (T : Wang.TileSet) (mark : Finset (Fin T.length)) : Prop :=
  ∃ (f : ℤ → ℤ → Fin T.length) (a b : ℤ × ℤ),
    a ∈ Wang.periodGroup f ∧ b ∈ Wang.periodGroup f ∧ a.1 * b.2 - a.2 * b.1 ≠ 0 ∧
    (∀ x y, HMatch T (f x y) (f (x + 1) y)) ∧
    (∀ x y, VMatch T (f x y) (f x (y + 1))) ∧
    ∃ x y, f x y ∈ mark

theorem independent_iff_axis_marked (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    HasDesignatedPeriodicTiling T mark ↔ AxisMarked mark (HMatch T) (VMatch T) := by
  constructor
  · rintro ⟨f, a, b, ha, hb, hd, hH, hV, x₀, y₀, hmark⟩
    obtain ⟨m, n, hm, hn, hx, hy⟩ := Wang.axis_periods_of_independent f a b ha hb hd
    exact ⟨fun x y => f (x₀ + x) (y₀ + y), m, n, hm, hn,
      fun x y => by simpa only [← add_assoc] using hH (x₀ + x) (y₀ + y),
      fun x y => by simpa only [← add_assoc] using hV (x₀ + x) (y₀ + y),
      fun x y => by simpa only [← add_assoc] using hx (x₀ + x) (y₀ + y),
      fun x y => by simpa only [← add_assoc] using hy (x₀ + x) (y₀ + y),
      by simpa only [add_zero] using hmark⟩
  · rintro ⟨f, m, n, hm, hn, hH, hV, hx, hy, hmark⟩
    refine ⟨f, (m, 0), (0, n), ?_, ?_, ?_, hH, hV, 0, 0, hmark⟩
    · change ∀ x y, f (x + m) (y + 0) = f x y
      simpa only [add_zero] using hx
    · change ∀ x y, f (x + 0) (y + n) = f x y
      simpa only [add_zero] using hy
    · change (m : ℤ) * n - 0 * 0 ≠ 0
      rw [zero_mul, sub_zero]
      exact mul_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')

theorem torus_of_axis_marked {T : Wang.TileSet} {mark : Finset (Fin T.length)}
    (h : AxisMarked mark (HMatch T) (VMatch T)) :
    ∃ (m n : ℕ) (f : Wang.TorusLayout T m n), Wang.torusValid T m n f ∧ f 0 0 ∈ mark := by
  obtain ⟨f, m, n, hm, hn, hH, hV, hx, hy, hmark⟩ := h
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨m, n, fun i j => f i.val j.val, ?_, ?_⟩
      · intro i j
        constructor
        · change HMatch T (f i.val j.val) (f (i + 1).val j.val)
          rw [Wang.fin_succ_val_cases]
          split_ifs with hi
          · simpa only [Nat.cast_add, Nat.cast_one] using hH i.val j.val
          · have he : (i.val : ℤ) + 1 = (m + 1 : ℕ) := by have := i.isLt; omega
            have hk := hH i.val j.val
            rw [he, show ((m + 1 : ℕ) : ℤ) = 0 + ((m + 1 : ℕ) : ℤ) by simp, hx] at hk
            exact hk
        · change VMatch T (f i.val j.val) (f i.val (j + 1).val)
          rw [Wang.fin_succ_val_cases]
          split_ifs with hj
          · simpa only [Nat.cast_add, Nat.cast_one] using hV i.val j.val
          · have he : (j.val : ℤ) + 1 = (n + 1 : ℕ) := by have := j.isLt; omega
            have hk := hV i.val j.val
            rw [he, show ((n + 1 : ℕ) : ℤ) = 0 + ((n + 1 : ℕ) : ℤ) by simp, hy] at hk
            exact hk
      · exact hmark

section AbstractExtraction

variable {R I G : Type*} [Ring R] [Fintype I] [Group G] [Finite G]

/-- The old finite-partition readout can insist on a designated origin:
select one nonzero marked idempotent and compress every site's partition
by that idempotent. The ambient algebra itself need not be commutative. -/
theorem marked_label_of_partitions (u v : G) (huv : Commute u v)
    (e : R) (q : G → I → R)
    (hq : ∀ a i, q a i * q a i = q a i)
    (hqe : ∀ a i, q a i * e = q a i)
    (hpart : ∀ a, ∑ i, q a i = e)
    (hcomm : ∀ a b i j, Commute (q a i) (q b j))
    (horth : ∀ i j, i ≠ j → q 1 i * q 1 j = 0)
    (mark : Finset I) (hm : (∑ i ∈ mark, q 1 i) ≠ 0)
    (H V : I → I → Prop)
    (hH : ∀ a i j, ¬ H i j → q a i * q (a * u) j = 0)
    (hV : ∀ a i j, ¬ V i j → q a i * q (a * v) j = 0) :
    AxisMarked mark H V := by
  classical
  have hm' : ∃ k ∈ mark, q 1 k ≠ 0 := by
    by_contra! hh
    exact hm (sum_eq_zero hh)
  obtain ⟨k, hk, hk₀⟩ := hm'
  let : Nonempty I := ⟨k⟩
  let c := q 1 k
  let p (a : G) (i : I) := c * q a i
  have hc : c * c = c := hq 1 k
  have hcq (a : G) (i : I) : Commute c (q a i) := hcomm 1 a k i
  have hprod (a b : G) (i j : I) : p a i * p b j = c * (q a i * q b j) := by
    change c * q a i * (c * q b j) = _
    rw [(hcq a i).symm.mul_mul_mul_comm, hc]
  have hp (a : G) (i : I) : p a i * p a i = p a i := by rw [hprod, hq]
  have hpc (a : G) (i : I) : p a i * c = p a i := by
    change (c * q a i) * c = c * q a i
    rw [mul_assoc, (hcq a i).symm.eq, ← mul_assoc, hc]
  have hsum (a : G) : ∑ i, p a i = c := by
    change ∑ i, c * q a i = c
    rw [← mul_sum, hpart, hqe]
  have hpcomm (a b : G) (i j : I) : Commute (p a i) (p b j) := by
    change p a i * p b j = p b j * p a i
    rw [hprod, hprod, (hcomm a b i j).eq]
  obtain ⟨d, label, hd, hlabel⟩ := finite_partition_labels c hk₀ hc p hp hpc hsum hpcomm
  have hz (a b : G) (hab : q a (label a) * q b (label b) = 0) : False :=
    hd (calc
      d = d * p a (label a) * p b (label b) := by rw [hlabel, hlabel]
      _ = 0 := by rw [mul_assoc, hprod, hab, mul_zero, mul_zero])
  have horigin : label 1 ∈ mark := by
    by_contra hbad
    have hne : k ≠ label 1 := fun hh => hbad (hh ▸ hk)
    exact hd (calc
      d = d * p 1 (label 1) := (hlabel 1).symm
      _ = 0 := by change d * (q 1 k * q 1 (label 1)) = 0; rw [horth _ _ hne, mul_zero])
  let f (x y : ℤ) := label (u ^ x * v ^ y)
  refine ⟨f, orderOf u, orderOf v, (isOfFinOrder_of_finite u).orderOf_pos,
    (isOfFinOrder_of_finite v).orderOf_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hh : u ^ (x + (1 : ℤ)) * v ^ y = (u ^ x * v ^ y) * u := by
      rw [zpow_add, zpow_one, mul_assoc, (huv.zpow_right y).eq, ← mul_assoc]
    have hstep (a : G) : H (label a) (label (a * u)) := by
      by_contra hbad
      exact hz a (a * u) (hH _ _ _ hbad)
    simpa only [f, hh] using hstep (u ^ x * v ^ y)
  · intro x y
    have hh : u ^ x * v ^ (y + (1 : ℤ)) = (u ^ x * v ^ y) * v := by
      rw [zpow_add, zpow_one, mul_assoc]
    have hstep (a : G) : V (label a) (label (a * v)) := by
      by_contra hbad
      exact hz a (a * v) (hV _ _ _ hbad)
    simpa only [f, hh] using hstep (u ^ x * v ^ y)
  · intro x y
    simp only [f, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
  · intro x y
    simp only [f, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
  · simpa only [f, zpow_zero, one_mul] using horigin

end AbstractExtraction

section Witness

variable {R : Type*} [Ring R] {T : Wang.TileSet}

/-- The literal distinguished element w, before any compression of generators. -/
def markValue (W : TilingWitness T R) (mark : Finset (Fin T.length)) : R :=
  ∑ i ∈ mark, W.e * W.Q i

/-- This proof uses the normalizing subgroup of the given translation units.
In particular, it does not suppose that arbitrary units normalize the corner. -/
theorem axis_marked_of_witness [Finite R] (W : TilingWitness T R)
    (mark : Finset (Fin T.length)) (hm : markValue W mark ≠ 0) :
    AxisMarked mark (HMatch T) (VMatch T) := by
  classical
  let U := ConjAct Rˣ
  let : Finite U := Finite.of_equiv Rˣ ConjAct.ofConjAct.symm.toEquiv
  let tr (j : Fin 2) : U := ConjAct.toConjAct (W.translate j)
  have hcon (j : Fin 2) (x : R) : tr j • x = ringUnitConj (W.translate j) x := by
    change ConjAct.toConjAct (W.translate j) • x = _
    simp only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, ringUnitConj]
  have htrcomm : Commute (tr 0) (tr 1) := by
    change ConjAct.toConjAct (W.translate 0) * ConjAct.toConjAct (W.translate 1) =
      ConjAct.toConjAct (W.translate 1) * ConjAct.toConjAct (W.translate 0)
    rw [← ConjAct.toConjAct_mul, ← ConjAct.toConjAct_mul, W.translateCommute.eq]
  let F : Set R := {W.e} ∪ Set.range (fun j : Fin 2 × Bool => W.s j.1 j.2) ∪ Set.range W.u
  have heF : W.e ∈ F := Or.inl (Or.inl rfl)
  have hsF (j : Fin 2) (b : Bool) : W.s j b ∈ F := Or.inl (Or.inr ⟨(j,b), rfl⟩)
  have huF (i : Fin T.length) : W.u i ∈ F := Or.inr ⟨i,rfl⟩
  have fixF (j : Fin 2) (x : R) (hx : x ∈ F) : tr j • x = x := by
    rw [hcon]
    rcases hx with ((hx | ⟨⟨k, b⟩, rfl⟩) | ⟨i, rfl⟩)
    · have h : x = W.e := hx
      subst x
      exact W.fixE j
    · exact W.fixS j k b
    · exact W.fixU j i
  have commF (i : Fin T.length) (x : R) (hx : x ∈ F) : Commute (W.Q i) x := by
    rcases hx with ((hx | ⟨⟨j,b⟩, rfl⟩) | ⟨k,rfl⟩)
    · have h : x = W.e := hx
      subst x
      exact W.qCommE i
    · exact W.qCommS i j b
    · exact W.qCommU i k
  have hb : (1 - W.e) * (1 - W.e) = 1 - W.e := by
    simp [mul_sub, sub_mul, W.idem]
  have hv : (1 - W.e) * W.v = W.v := by
    calc
      _ = (1 - W.e) * ((1 - W.e) * W.v * W.e) :=
        congrArg ((1 - W.e) * ·) W.vSupport.symm
      _ = W.v := by rw [← mul_assoc, ← mul_assoc, hb, W.vSupport]
  let A := Subring.closure (insert W.v F)
  let G : Subgroup U := cornerNormalizer A W.e
  let : MulSemiringAction G R := MulSemiringAction.compHom R G.subtype
  have tr_mem (j : Fin 2) : tr j ∈ G := by
    have hmove : tr j • W.v = W.s j false * W.v := (hcon j _).trans (W.moveV j)
    exact mem_cornerNormalizer_single_moving (tr j) W.e W.v (W.s j false) (W.s j true)
      F heF (hsF j false) (hsF j true) (fixF j) hmove
      (inverse_translation_of_corner_inverse (tr j) (1 - W.e) W.v _ _
        (W.sLeftInv j) hv (fixF j _ (hsF j true)) hmove)
  let step (j : Fin 2) : G := ⟨tr j, tr_mem j⟩
  have hstep : Commute (step 0) (step 1) := Subtype.ext htrcomm.eq
  let p (i : Fin T.length) := W.e * W.Q i
  let q (a : G) (i : Fin T.length) := a • p i
  have hmem (i : Fin T.length) : p i ∈ A := by
    change W.e * W.Q i ∈ A
    rw [W.qFactor]
    exact A.mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ (huF i)))
      (Subring.subset_closure (Set.mem_insert ..))
  have hcommA (i : Fin T.length) (x : R) (hx : x ∈ A) : Commute (W.Q i) x := by
    apply commute_closure_of_commute_generators (W.Q i) (insert W.v F) _ x hx
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact W.qCommV i
    · exact commF i y hy
  have hpmul (i k : Fin T.length) : p i * p k = if i = k then p i else 0 := by
    change (W.e * W.Q i) * (W.e * W.Q k) = _
    rw [(W.qCommE i).mul_mul_mul_comm, W.idem, W.qMul]
    split_ifs <;> simp [p]
  have hpeq (i : Fin T.length) : p i * W.e = p i := by
    change (W.e * W.Q i) * W.e = W.e * W.Q i
    rw [mul_assoc, (W.qCommE i).eq, ← mul_assoc, W.idem]
  have hqfix (a : G) : a • W.e = W.e := a.2.1
  have hqmul (a : G) (i : Fin T.length) : q a i * q a i = q a i := by
    have hp₀ : p i * p i = p i := by rw [hpmul, ite_eq_left rfl]
    change (a • p i) * (a • p i) = a • p i
    rw [← smul_mul', hp₀]
  have hqe (a : G) (i : Fin T.length) : q a i * W.e = q a i := by
    simpa only [q, smul_mul', hqfix] using congrArg (fun x : R => a • x) (hpeq i)
  have hpart (a : G) : ∑ i, q a i = W.e := by
    simp only [q, p, ← Finset.smul_sum, ← Finset.mul_sum, W.qSum, mul_one, hqfix]
  have hqcomm (a b : G) (i j : Fin T.length) : Commute (q a i) (q b j) := by
    have hbmem : a⁻¹ • q b j ∈ A := (a⁻¹).2.2.1 _ (b.2.2.1 _ (hmem j))
    have h₀ := congrArg (fun x : R => a • x) (hcommA i _ hbmem).eq
    have h₁ : Commute (a • W.Q i) (q b j) := by
      change (a • W.Q i) * q b j = q b j * (a • W.Q i)
      simpa only [smul_mul', smul_inv_smul] using h₀
    have h₂ : Commute W.e (q b j) := by
      have hp₀ : Commute W.e (p j) :=
        Commute.mul_right (Commute.refl W.e) (W.qCommE j).symm
      change W.e * q b j = q b j * W.e
      simpa only [q, smul_mul', hqfix] using congrArg (fun x : R => b • x) hp₀.eq
    have h₃ : q a i = W.e * (a • W.Q i) := by simp only [q, p, smul_mul', hqfix]
    rw [h₃]
    exact Commute.mul_left h₂ h₁
  have horth (i j : Fin T.length) (hn : i ≠ j) : q 1 i * q 1 j = 0 := by
    simp only [q, one_smul, hpmul, ite_eq_right hn]
  have hmark : (∑ i ∈ mark, q 1 i) ≠ 0 := by
    simpa only [q, p, one_smul, markValue] using hm
  have htranslate (j : Fin 2) (i : Fin T.length) :
      step j • p i = W.e * ringUnitConj (W.translate j) (W.Q i) := by
    change tr j • (W.e * W.Q i) = _
    rw [smul_mul', hcon, hcon, W.fixE]
  have hforbid (a : G) (j : Fin 2) (i k : Fin T.length)
      (hh : p i * (W.e * ringUnitConj (W.translate j) (W.Q k)) = 0) :
      q a i * q (a * step j) k = 0 := by
    have hz := congrArg (fun x : R => a • x) hh
    simpa only [q, mul_smul, smul_mul', smul_zero, htranslate] using hz
  exact marked_label_of_partitions (step 0) (step 1) hstep W.e q
    hqmul hqe hpart hqcomm horth mark hmark (HMatch T) (VMatch T)
    (fun a i k h => hforbid a 0 i k (W.forbiddenH i k h))
    (fun a i k h => hforbid a 1 i k (W.forbiddenV i k h))

open TorusRepresentation in
/-- Evaluate the sum defining w at the marked zeroth torus summand. -/
theorem ofTorus_mark_nonzero (m n : ℕ) (f : Wang.TorusLayout T m n)
    (hf : Wang.torusValid T m n f) (mark : Finset (Fin T.length)) (hm : f 0 0 ∈ mark) :
    markValue (TilingWitness.ofTorus T m n f hf) mark ≠ 0 := by
  classical
  let X := Fin (m + 1) × Fin (n + 1)
  let probe : End X →+ ZMod 2 :=
    { toFun := fun L => L (fun _ _ => 1) (0, 0) none
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let W := TilingWitness.ofTorus T m n f hf
  have hprobe (i : Fin T.length) :
      probe (W.e * W.Q i) = if f 0 0 = i then 1 else 0 := rfl
  intro h
  have hz := congrArg probe h
  change probe (markValue W mark) = probe 0 at hz
  rw [map_zero, markValue, map_sum] at hz
  simp only [hprobe] at hz
  have hone : (∑ i ∈ mark, if f 0 0 = i then (1 : ZMod 2) else 0) = 1 := by
    rw [sum_eq_single_of_mem (f 0 0) hm]
    · exact ite_eq_left (show f 0 0 = f 0 0 from rfl)
    · intro i _ hi
      exact ite_eq_right (Ne.symm hi)
  exact one_ne_zero (hone.symm.trans hz)

end Witness


open RelatorExpr in
/-- Executable sum of the degree-two monomials eQᵢ for designated tiles. -/
def markExpression {T : Wang.TileSet} (mark : Finset (Fin T.length)) :
    RelatorExpr (TilingGenerator T.length) :=
  sum (((List.finRange T.length).filter fun i => decide (i ∈ mark)).map
    fun i => var .e * var (.q i))

theorem eval_markExpression {R : Type*} [Ring R] {T : Wang.TileSet}
    (f : TilingGenerator T.length → R) (mark : Finset (Fin T.length)) :
    RelatorExpr.eval f (markExpression mark) = ∑ i ∈ mark, f .e * f (.q i) := by
  classical
  rw [markExpression, RelatorExpr.eval_sum, List.map_map]
  let l := (List.finRange T.length).filter fun i => decide (i ∈ mark)
  change (l.map (fun i => f .e * f (.q i))).sum = _
  have hnd : l.Nodup := (List.nodup_finRange _).filter _
  have hs : l.toFinset = mark := by
    ext i
    simp [l]
  calc
    _ = ∑ i ∈ l.toFinset, f .e * f (.q i) := (List.sum_toFinset _ hnd).symm
    _ = _ := by rw [hs]

/-- The exact tile-algebra interface between §§4.1 and 8: the finite homomorphism
kills the literal tile relators and separates w, not merely e. -/
theorem designated_periodic_iff_finite_relator_model (T : Wang.TileSet)
    (mark : Finset (Fin T.length)) :
    HasDesignatedPeriodicTiling T mark ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (φ : FreeAlgebra (ZMod 2) (TilingGenerator T.length) →ₐ[ZMod 2] R),
        φ (markExpression mark).polynomial ≠ 0 ∧
        ∀ p ∈ tilingRelators T, φ p.polynomial = 0 := by
  constructor
  · intro h
    obtain ⟨m, n, f, hf, hm⟩ := torus_of_axis_marked ((independent_iff_axis_marked T mark).1 h)
    let W := TilingWitness.ofTorus T m n f hf
    refine ⟨TorusRepresentation.End (Fin (m + 1) × Fin (n + 1)), inferInstance, inferInstance,
      TorusRepresentation.end_finite, FreeAlgebra.lift (ZMod 2) W.assignment, ?_, ?_⟩
    · rw [RelatorExpr.lift_polynomial, eval_markExpression]
      exact ofTorus_mark_nonzero m n f hf mark hm
    · intro p hp
      rw [RelatorExpr.lift_polynomial]
      exact (tilingRelators_vanish_iff W.assignment W.nonzero).2 ⟨W, rfl⟩ p hp
  · rintro ⟨R, hR, hA, hF, φ, hφ, hrel⟩
    let f := fun x => φ (FreeAlgebra.ι (ZMod 2) x)
    have hLift : FreeAlgebra.lift (ZMod 2) f = φ := by
      ext x
      exact FreeAlgebra.lift_ι_apply f x
    have hw : RelatorExpr.eval f (markExpression mark) ≠ 0 := by
      rw [← RelatorExpr.lift_polynomial, hLift]
      exact hφ
    have he : f .e ≠ 0 := by
      intro hzero
      apply hw
      rw [eval_markExpression]
      simp only [hzero, zero_mul, sum_const_zero]
    obtain ⟨W, hW⟩ := (tilingRelators_vanish_iff f he).1 (fun p hp => by
      rw [← RelatorExpr.lift_polynomial, hLift]
      exact hrel p hp)
    have hm : markValue W mark ≠ 0 := by
      rwa [← hW, eval_markExpression] at hw
    exact (independent_iff_axis_marked T mark).2 (axis_marked_of_witness W mark hm)

/-- The exact contradiction needed once §8 has manufactured its finite image. -/
theorem no_finite_model_without_designated_periodic_tiling (T : Wang.TileSet)
    (mark : Finset (Fin T.length)) (h : ¬ HasDesignatedPeriodicTiling T mark)
    {R : Type} [Ring R] [Algebra (ZMod 2) R] [Finite R]
    (φ : FreeAlgebra (ZMod 2) (TilingGenerator T.length) →ₐ[ZMod 2] R)
    (hrel : ∀ p ∈ tilingRelators T, φ p.polynomial = 0) :
    φ (markExpression mark).polynomial = 0 := by
  by_contra hw
  exact h ((designated_periodic_iff_finite_relator_model T mark).2
    ⟨R, inferInstance, inferInstance, inferInstance, φ, hw, hrel⟩)

end HaltingLCS.DesignatedCorner

#print axioms HaltingLCS.DesignatedCorner.independent_iff_axis_marked
#print axioms HaltingLCS.DesignatedCorner.torus_of_axis_marked
#print axioms HaltingLCS.DesignatedCorner.marked_label_of_partitions
#print axioms HaltingLCS.DesignatedCorner.axis_marked_of_witness
#print axioms HaltingLCS.DesignatedCorner.ofTorus_mark_nonzero
#print axioms HaltingLCS.DesignatedCorner.eval_markExpression
#print axioms HaltingLCS.DesignatedCorner.designated_periodic_iff_finite_relator_model
#print axioms HaltingLCS.DesignatedCorner.no_finite_model_without_designated_periodic_tiling
