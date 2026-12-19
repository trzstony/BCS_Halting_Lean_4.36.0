module

public import Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianRecursion
public import Papers.LowTotalDegree.BCSHalting.RationalSOSWordSearch
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! The certificate checker is primitive recursive whenever its word
operations are. This proves the finite-check branch of total search. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RationalSOSCheckerRecursion

open Primrec RationalSOSWordChecker RationalSOSWordSearch PrimitiveGaussianRecursion

variable {W : Type} [Primcodable W]

private abbrev Monomial (W : Type) := W × PrimitiveGaussianCodes.Code

theorem neg_rec : Primrec (polynomialNeg (W := W)) :=
  list_map .id ((fst.comp snd).pair (PrimitiveGaussianRecursion.neg_rec.comp (snd.comp snd)))

theorem star_rec (inv : W → W) (hi : Primrec inv) : Primrec (polynomialStar inv) :=
  list_map .id ((hi.comp (fst.comp snd)).pair (conj_rec.comp (snd.comp snd)))

theorem scale_rec : Primrec₂ (polynomialScale (W := W)) :=
  list_map snd ((fst.comp snd).pair
    (PrimitiveGaussianRecursion.scale_rec.comp (fst.comp fst) (snd.comp snd)))

theorem mul_rec (mul : W → W → W) (hm : Primrec₂ mul) : Primrec₂ (polynomialMul mul) :=
  list_flatMap fst <| list_map (snd.comp fst) <|
    (hm.comp (fst.comp (snd.comp fst)) (fst.comp snd)).pair
      (PrimitiveGaussianRecursion.mul_rec.comp (snd.comp (snd.comp fst)) (snd.comp snd))

theorem expand_rec (mul : W → W → W) (inv : W → W) (hm : Primrec₂ mul) (hi : Primrec inv) :
    Primrec (expand mul inv) :=
  list_flatMap .id <| scale_rec.comp (fst.comp snd) <|
    (mul_rec mul hm).comp ((star_rec inv hi).comp (snd.comp snd)) (snd.comp snd)

private def coeffFold (eqWord : W → W → Bool) (w : W) (p : Poly W) :
    PrimitiveGaussianCodes.Code :=
  p.foldr (fun (g, c) acc => bif eqWord g w then PrimitiveGaussianCodes.add c acc else acc)
    PrimitiveGaussianCodes.zeroG

omit [Primcodable W] in
private theorem coeffFold_eq (eqWord : W → W → Bool) (w : W) (p : Poly W) :
    coeffFold eqWord w p = coeffAt eqWord w p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨g, c⟩
    unfold coeffFold at ih ⊢
    simp only [List.foldr_cons, ih, coeffAt]
    cases eqWord g w <;> rfl

theorem coeffAt_rec (eqWord : W → W → Bool) (h : Primrec₂ eqWord) :
    Primrec₂ (coeffAt eqWord) := by
  apply Primrec₂.of_eq _ (coeffFold_eq eqWord)
  exact list_foldr snd (const PrimitiveGaussianCodes.zeroG) <|
    to₂ <| Primrec.cond (h.comp (fst.comp (fst.comp snd)) (fst.comp fst))
      (add_rec.comp (snd.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)

theorem polynomialZero_rec (eqWord : W → W → Bool) (h : Primrec₂ eqWord) :
    Primrec (polynomialZero eqWord) :=
  list_all .id (isZero_rec.comp ((coeffAt_rec eqWord h).comp (fst.comp snd) fst))

theorem accepts_rec (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (h : Primrec₂ eqWord) (hm : Primrec₂ mul) (hi : Primrec inv) :
    Primrec₂ (accepts eqWord mul inv) :=
  Primrec.and.comp
    (list_all snd (ratNonneg_rec.comp (fst.comp snd)))
    ((polynomialZero_rec eqWord h).comp <|
      list_append.comp ((expand_rec mul inv hm hi).comp snd) (neg_rec.comp fst))

theorem acceptedAt_rec (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (h : Primrec₂ eqWord) (hm : Primrec₂ mul) (hi : Primrec inv) :
    Primrec₂ (acceptedAt eqWord mul inv) := by
  have p : Primrec fun z : (Poly W × ℕ) × Certificate W =>
      accepts eqWord mul inv z.1.1 z.2 :=
    (accepts_rec eqWord mul inv h hm hi).comp (fst.comp fst) snd
  apply (option_casesOn (Primrec.decode.comp snd) (const false) p.to₂).of_eq
  intro z
  unfold acceptedAt
  cases Encodable.decode (α := Certificate W) z.2 <;> rfl

end Papers.LowTotalDegree.BCSHalting.RationalSOSCheckerRecursion
