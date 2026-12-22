import HaltingLCSLocalCertificateBound

/-! The common proof-length bound applies to the three actual systems;
only the input word-length bound determines it. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace HaltingLCS.LocalCertificates

open Finset Papers.LowTotalDegree.BCSHalting
open BaseNormalClosureCertificate BaseGame BaseSlofstraCompiler
open HaltingLCSWeightedRounding LocalWeighted LocalWord
open HaltingGroupWitness (Word)

variable {X V : Type} [DecidableEq V]
variable (D : Layout X V) (L : ∀ x : X, Fin 3 ≃ {j // j ∈ D.support x})

def relatorLetters : Relator V X → List (Option V × Bool)
  | .inl (.inl j) => [(j, true), (j, true)]
  | .inl (.inr j) => [(none, true), (some j, true), (none, false), (some j, false)]
  | .inr ⟨x, r⟩ => (rowWord (rowName D L x) r).map (fun j => (some j, true)) ++
      if rowSign (D.rhs x) r then [(none, true)] else []

theorem relatorLetters_length (r : Relator V X) : (relatorLetters D L r).length ≤ 5 := by
  rcases r with (j | j) | ⟨x, r⟩
  · norm_num [relatorLetters]
  · norm_num [relatorLetters]
  · have h := rowWord_length (rowName D L x) r
    simp only [relatorLetters, List.length_append, List.length_map]
    split <;> simp_all <;> omega

theorem mk_positive_letters {A V : Type} (f : A → Option V) (l : List A) :
    FreeGroup.mk (l.map (fun j => (f j, true))) =
      HaltingConjugacyWords.eval (fun j => FreeGroup.of (f j)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change FreeGroup.mk ([(f a, true)] ++ l.map _) = _
    rw [← FreeGroup.mul_mk, FreeGroup.mk_eq_of, ih, HaltingConjugacyWords.eval_cons]

theorem mk_relatorLetters (r : Relator V X) :
    FreeGroup.mk (relatorLetters D L r) = relator D L r := by
  rcases r with (j | j) | ⟨x, r⟩
  · rfl
  · rfl
  · rw [relatorLetters, ← FreeGroup.mul_mk, mk_positive_letters]
    cases hs : rowSign (D.rhs x) r <;>
      simp [relator, hs, marker, FreeGroup.one_eq_mk] <;> rfl

private def niceEquiv (V C : Type) : NiceVar V C ≃ V ⊕ V ⊕ V ⊕ V ⊕ Unit ⊕ C where
  toFun
    | .old v => .inl v
    | .y v => .inr (.inl v)
    | .z v => .inr (.inr (.inl v))
    | .w v => .inr (.inr (.inr (.inl v)))
    | .f => .inr (.inr (.inr (.inr (.inl ()))))
    | .cross c => .inr (.inr (.inr (.inr (.inr c))))
  invFun
    | .inl v => .old v
    | .inr (.inl v) => .y v
    | .inr (.inr (.inl v)) => .z v
    | .inr (.inr (.inr (.inl v))) => .w v
    | .inr (.inr (.inr (.inr (.inl ())))) => .f
    | .inr (.inr (.inr (.inr (.inr c)))) => .cross c
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (a | a | a | a | ⟨⟩ | a) <;> rfl

private def sixEquiv (V C : Type) : SixVar V C ≃ V ⊕ (C × Fin 7) where
  toFun
    | .old v => .inl v
    | .aux c i => .inr (c, i)
  invFun
    | .inl v => .old v
    | .inr (c, i) => .aux c i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (v | ⟨c, i⟩) <;> rfl

theorem optionFinalVar_card {V C : Type} [Fintype V] [Fintype C] :
    Fintype.card (Option (FinalVar V C)) = 11 * Fintype.card V + 8 * Fintype.card C + 2 := by
  simp only [Fintype.card_option, FinalVar]
  rw [Fintype.card_congr (sixEquiv _ _)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [Fintype.card_congr (niceEquiv _ _)]
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

theorem supported_option_card {I : Type} [DecidableEq I] (w : List I) (N : ℕ)
    (hw : w.length ≤ N) :
    Fintype.card (Option (LVar (Names w) (supportedWord w).length)) ≤ 11 * N ^ 2 + 95 * N + 57 := by
  have hA : Fintype.card (Names w) ≤ N := by
    simpa using (List.toFinset_card_le (l := w)).trans hw
  have hn : (supportedWord w).length ≤ N := by simpa using hw
  have hc := conj_count (I := Names w) (supportedWord w).length
  have hv := var_count (I := Names w) (supportedWord w).length
  have hsq : (Fintype.card (Names w)) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hA _
  change Fintype.card (Option (FinalVar _ _)) ≤ _
  rw [optionFinalVar_card]
  omega

def wordLetters {I R : Type} [DecidableEq I] (rels : R → Word I) (W : Word I)
    (k : R ⊕ Unit) : List (Option (WordVar rels W k) × Bool) :=
  (supportedWord (rewritten rels W k)).map
    (fun i => (some (publicName (supportedWord (rewritten rels W k)) i), true))

theorem mk_wordLetters {I R : Type} [DecidableEq I] (rels : R → Word I)
    (W : Word I) (k : R ⊕ Unit) :
    FreeGroup.mk (wordLetters rels W k) = wordTarget rels W k :=
  mk_positive_letters _ _

def markerLetters : List (Option MarkerVar × Bool) :=
  [(some LocalMarker.localT, true), (some LocalMarker.publicJ, true),
    (some LocalMarker.localT, false), (none, false), (some LocalMarker.publicJ, false)]

theorem mk_markerLetters : FreeGroup.mk markerLetters = markerTarget := rfl

noncomputable def embedFin {A : Type} [Fintype A] {N : ℕ} (h : Fintype.card A ≤ N) :
    A ↪ Fin N :=
  (Fintype.equivFin A).toEmbedding.trans ⟨Fin.castLE h, Fin.castLE_injective _⟩

theorem concrete_uniform_certificate_bound (L₀ : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧
      (∀ (I R : Type) [DecidableEq I] (rels : R → Word I) (W : Word I),
        (∀ r, (rels r).length ≤ L₀) → W.length ≤ L₀ →
        ∀ (k : R ⊕ Unit)
          (L : ∀ x : WordRow rels W k,
            Fin 3 ≃ {v // v ∈ (LocalWord.layout (supportedWord (rewritten rels W k))).support x}),
          Fintype.card (WordRow rels W k) ≤ K ∧
          ∃ C : List (Letter (F (WordVar rels W k)) (Relator (WordVar rels W k) (WordRow rels W k))),
            BaseNormalClosureCertificate.eval (relator _ L) C = wordTarget rels W k ∧ C.length ≤ K) ∧
      (∀ L : ∀ x : MarkerRow, Fin 3 ≃ {v // v ∈ LocalMarker.layout.support x},
        Fintype.card MarkerRow ≤ K ∧ ∃ C : List (Letter (F MarkerVar) (Relator MarkerVar MarkerRow)),
          BaseNormalClosureCertificate.eval (relator _ L) C = markerTarget ∧ C.length ≤ K) := by
  let n := 4 * L₀ + 3
  let s := max 98 (11 * n ^ 2 + 95 * n + 57)
  obtain ⟨B, hB, hbound⟩ := uniform_word_certificate_bound s 5 (max n 5)
  let K := max B (max 75 (9 * n ^ 2 + 75 * n + 40))
  have hBK : B ≤ K := le_max_left _ _
  refine ⟨K, hB.trans hBK, ?_, ?_⟩
  · intro I R _ rels W hRel hW k L
    let w := rewritten rels W k
    let D := LocalWord.layout (supportedWord w)
    letI : DecidableEq (WordVar rels W k) := by
      rcases k with k | b
      · exact localVarDecEq rels W (.inl k)
      · cases b
        exact localVarDecEq rels W (.inr false)
    have hw : w.length ≤ n := by
      apply (rewritten_length rels W L₀ hRel k).trans
      change max (2 * L₀) (4 * W.length + 3) ≤ 4 * L₀ + 3
      omega
    have hr : Fintype.card (WordRow rels W k) ≤ 9 * n ^ 2 + 75 * n + 40 :=
      supported_row_count w n hw
    have hs : Fintype.card (Option (WordVar rels W k)) ≤ s :=
      (supported_option_card w n hw).trans (le_max_right _ _)
    have hwl : (wordLetters rels W k).length ≤ max n 5 := by
      simpa [wordLetters] using hw.trans (le_max_left n 5)
    have hcert := word_certificate rels W k L
    have hfun : (fun j => FreeGroup.mk (relatorLetters D L j)) = relator D L :=
      funext (mk_relatorLetters D L)
    obtain ⟨C, hC, hcLen⟩ := hbound _ _ (embedFin hs) (relatorLetters D L)
      (wordLetters rels W k) (relatorLetters_length D L) hwl (by
        rw [hfun, mk_wordLetters]
        exact hcert)
    rw [hfun, mk_wordLetters] at hC
    exact ⟨hr.trans ((le_max_right _ _).trans (le_max_right _ _)), C, hC, hcLen.trans hBK⟩
  · intro L
    have hs : Fintype.card (Option MarkerVar) ≤ s := by
      apply le_trans _ (le_max_left 98 _)
      decide
    have hwl : markerLetters.length ≤ max n 5 := le_max_right _ _
    have hcert := marker_certificate L
    have hfun : (fun j => FreeGroup.mk (relatorLetters LocalMarker.layout L j)) =
        relator LocalMarker.layout L := funext (mk_relatorLetters _ L)
    obtain ⟨C, hC, hcLen⟩ := hbound _ _ (embedFin hs) (relatorLetters LocalMarker.layout L)
      markerLetters (relatorLetters_length _ L) hwl (by
        rw [hfun, mk_markerLetters]
        exact hcert)
    rw [hfun, mk_markerLetters] at hC
    exact ⟨marker_row_count.le.trans ((le_max_left _ _).trans (le_max_right _ _)), C, hC, hcLen.trans hBK⟩

end HaltingLCS.LocalCertificates
