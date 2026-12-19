module

public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericCodes
public import Papers.LowTotalDegree.BCSHalting.BaseSolutionPresentationOrdered
public import Mathlib.Computability.RE
import Mathlib.Tactic

/-! Numeric free words for the exact LCS-derived group presentation:
row words with parity, nontrivial ordered incidence commutators,
involution checks, and centrality checks. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseNumericGroupRelators

open Primrec Encodable BaseLayoutNumericCodes
open BaseGame BaseRowOrder BaseStrategyApproximationOrdered BaseSolutionPresentationOrdered
open HaltingConjugacyWords

abbrev RawWord := List (ℕ × Bool)
abbrev Row := List ℕ × Bool

def liftRow (v : List ℕ) : RawWord := v.map fun a => (left a, true)

def parityWord (r : Row) : RawWord :=
  liftRow r.1 ++ if r.2 then [(right 0, true)] else []

def incidenceWord (p : ℕ) : RawWord :=
  let v := left p.unpair.2.unpair.1
  let w := left p.unpair.2.unpair.2
  [(v, true), (w, true), (v, true), (w, true)]

def involutionWord (v : ℕ) : RawWord := [(v, true), (v, true)]

def centralWord (v : ℕ) : RawWord :=
  [(right 0, true), (left v, true), (right 0, false), (left v, false)]

def checkWord {A : Type} (row : A → ℕ → Row) : A → ℕ → RawWord :=
  branch (branch (fun a i => parityWord (row a i)) (fun _ p => incidenceWord p))
    (branch (fun _ i => involutionWord i) (fun _ i => centralWord i))

theorem liftRow_rec : Primrec liftRow :=
  list_map .id (((left_rec.comp snd).pair (const true)).to₂)

theorem parityWord_rec : Primrec parityWord :=
  list_append.comp (liftRow_rec.comp fst)
    (Primrec.ite (Primrec.eq.comp snd (const true)) (const [(right 0, true)]) (const []))

theorem incidenceWord_rec : Primrec incidenceWord := by
  have hc : Primrec fun p : ℕ => p.unpair.2.unpair := unpair.comp (snd.comp unpair)
  have hx := (left_rec.comp (fst.comp hc)).pair (const true)
  have hy := (left_rec.comp (snd.comp hc)).pair (const true)
  exact list_cons.comp hx (list_cons.comp hy (list_cons.comp hx (list_cons.comp hy (const []))))

theorem involutionWord_rec : Primrec involutionWord :=
  list_cons.comp (Primrec.id.pair (const true))
    (list_cons.comp (Primrec.id.pair (const true)) (const []))

theorem centralWord_rec : Primrec centralWord :=
  list_cons.comp (const _) (list_cons.comp (left_rec.pair (const true))
    (list_cons.comp (const _) (list_cons.comp (left_rec.pair (const false)) (const []))))

theorem checkWord_rec {A : Type} [Primcodable A] (row : A → ℕ → Row) (hrow : Primrec₂ row) :
    Primrec₂ (checkWord row) :=
  branch_rec _ _ (branch_rec _ _ (parityWord_rec.comp hrow) (incidenceWord_rec.comp snd))
    (branch_rec _ _ (involutionWord_rec.comp snd) (centralWord_rec.comp snd))


theorem checkWord_computable {A : Type} [Primcodable A] (row : A → ℕ → Row)
    (hrow : Computable₂ row) : Computable₂ (checkWord row) := by
  have he : Primrec₂ (checkWord (fun (v : Row) (_ : ℕ) => v)) :=
    checkWord_rec _ fst
  have hq : Computable fun z : A × ℕ => z.2.div2.div2 :=
    (nat_div2.comp (nat_div2.comp snd)).to_comp
  refine (he.to_comp.comp (hrow.comp Computable.fst hq) Computable.snd).of_eq ?_
  intro z
  unfold checkWord branch
  cases z.2.bodd <;> cases z.2.div2.bodd <;> rfl

section Exact

variable {X V : Type} [Encodable X] [Encodable V] [DecidableEq V] (D : Layout X V)

local instance incPairEncodable : Encodable (IncPair D) :=
  inferInstanceAs (Encodable {p : X × V × V //
    p.2.1 ∈ D.support p.1 ∧ p.2.2 ∈ D.support p.1 ∧ p.2.1 ≠ p.2.2})

/-- Map the typed free generators to their exact numeric codes. -/
def codeHom : FreeGroup (Gen V) →* FreeGroup ℕ := FreeGroup.lift fun v =>
  FreeGroup.of (encode v)

omit [DecidableEq V] in
private theorem liftRow_exact (v : List V) :
    FreeGroup.mk (liftRow (v.map encode)) = codeHom (genWord v) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    change FreeGroup.mk ((left (encode x), true) :: liftRow (xs.map encode)) =
      codeHom ((FreeGroup.of (.inl x)) * genWord xs)
    change FreeGroup.mk ([(left (encode x), true)] ++ liftRow (xs.map encode)) = _
    rw [← FreeGroup.mul_mk, ih, map_mul]
    rfl

variable {A : Type} (row : A → ℕ → Row) (a : A) (O : Order D)

theorem checkWord_exact (h : ∀ x, row a (encode x) = ((O.letters x).map encode, D.rhs x))
    (q : checkIdx D) :
    FreeGroup.mk (checkWord row a (encode q)) = codeHom (relator D O q) := by
  rcases q with (x | p) | (v | v)
  · change FreeGroup.mk (checkWord row a (left (left (encode x)))) = _
    simp only [checkWord, branch_left, h, parityWord, ← FreeGroup.mul_mk, liftRow_exact]
    cases hb : D.rhs x <;> simp [relator, word, sign, hb, codeHom] <;> rfl
  · change FreeGroup.mk (checkWord row a (left (right (Nat.pair (encode p.val.1)
      (Nat.pair (encode p.val.2.1) (encode p.val.2.2)))))) = _
    simp only [checkWord, branch_left, branch_right, incidenceWord, Nat.unpair_pair]
    rfl
  · change FreeGroup.mk (checkWord row a (right (left (encode v)))) = _
    simp only [checkWord, branch_left, branch_right, involutionWord]
    rfl
  · change FreeGroup.mk (checkWord row a (right (right (encode v)))) = _
    simp only [checkWord, branch_right, centralWord]
    rfl

end Exact

end Papers.LowTotalDegree.BCSHalting.BaseNumericGroupRelators
