module

public import Papers.LowTotalDegree.BCSHalting.BaseCodeRecognition
public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericTable
import Mathlib.Tactic

/-! Decidable code membership for every machine-varying Slofstra
variable and row alphabet. A dependent position uses the actual length
of the relator looked up by its original encoded key. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseDynamicAlphabet

open Primrec Encodable BaseCodeRecognition
open BaseLayoutNumericConjugacy HaltingLinearCompiler BaseSlofstraCompiler MatrixMachineCodeOrder

abbrev Inputs := List ℕ × Table

def letters (A : Inputs) : Validator := fun i => A.1.contains i

def keys (A : Inputs) : Validator := fun i => (A.2.lookup i).isSome

def position (A : Inputs) (extra : ℕ) : Validator :=
  sigma (keys A) (fun k => prod bool (fin ((wordAt A.2 k).length + extra)))

def varCodeValid (A : Inputs) : Validator :=
  let l := letters A
  sum l (sum l (sum (prod l l) (sum unit (sum bool (sum l
    (sum (position A 1) (sum unit unit)))))))

def conjCodeValid (A : Inputs) : Validator :=
  let l := letters A
  sum l (sum (prod l bool) (sum (position A 0) unit))

def niceCodeValid (A : Inputs) : Validator :=
  let v := varCodeValid A
  sum v (sum v (sum v (sum v (sum unit (conjCodeValid A)))))

def finalVarValid (A : Inputs) : Validator :=
  sum (niceCodeValid A) (prod (sum (varCodeValid A) (conjCodeValid A)) (fin 7))

def finalRowValid (A : Inputs) : Validator :=
  let l := letters A
  let v := varCodeValid A
  let c := conjCodeValid A
  sum (sum (sum (prod l l) unit) (sum v (sum v c))) (prod (sum v c) (fin 6))

theorem letters_rec : Primrec₂ letters := by
  have h := list_any (f := fun z : Inputs × ℕ => z.1.1) (fst.comp fst)
    ((Primrec.beq.comp (snd.comp fst) snd).to₂)
  exact h.of_eq fun z => by
    change z.1.1.any (z.2 == ·) = z.1.1.contains z.2
    rw [List.contains_eq_any_beq]

theorem keys_rec : Primrec₂ keys :=
  option_isSome.comp (listLookup.comp snd (snd.comp fst))

private theorem const_rec {A : Type} [Primcodable A] {p : Validator} (hp : Primrec p) :
    Primrec₂ (fun (_ : A) => p) := hp.comp snd

theorem position_rec (e : ℕ) : Primrec₂ (fun A => position A e) := by
  let Z := Inputs × ℕ
  have hw : Primrec fun z : Z => wordAt z.1.2 z.2 := wordAt_rec.comp (snd.comp fst) snd
  apply sigma_rec keys_rec
  exact prod_rec (const_rec bool_rec)
    (fin_rec.comp ((nat_add.comp (list_length.comp hw) (const e)).comp fst) snd)

theorem varCodeValid_rec : Primrec₂ varCodeValid := by
  have hl := letters_rec
  have hu : Primrec₂ (fun (_ : Inputs) => unit) := const_rec unit_rec
  have hb : Primrec₂ (fun (_ : Inputs) => bool) := const_rec bool_rec
  exact sum_rec hl (sum_rec hl (sum_rec (prod_rec hl hl) (sum_rec hu (sum_rec hb
    (sum_rec hl (sum_rec (position_rec 1) (sum_rec hu hu)))))))

theorem conjCodeValid_rec : Primrec₂ conjCodeValid :=
  sum_rec letters_rec (sum_rec (prod_rec letters_rec (const_rec bool_rec))
    (sum_rec (position_rec 0) (const_rec unit_rec)))

theorem niceCodeValid_rec : Primrec₂ niceCodeValid :=
  sum_rec varCodeValid_rec (sum_rec varCodeValid_rec (sum_rec varCodeValid_rec
    (sum_rec varCodeValid_rec (sum_rec (const_rec unit_rec) conjCodeValid_rec))))

theorem finalVarValid_rec : Primrec₂ finalVarValid :=
  sum_rec niceCodeValid_rec (prod_rec (sum_rec varCodeValid_rec conjCodeValid_rec)
    (const_rec (fin_rec.comp (const 7) .id)))

theorem finalRowValid_rec : Primrec₂ finalRowValid :=
  sum_rec (sum_rec (sum_rec (prod_rec letters_rec letters_rec) (const_rec unit_rec))
    (sum_rec varCodeValid_rec (sum_rec varCodeValid_rec conjCodeValid_rec)))
    (prod_rec (sum_rec varCodeValid_rec conjCodeValid_rec)
      (const_rec (fin_rec.comp (const 6) .id)))

section Exact

variable {I K : Type} [Encodable I] [Encodable K] (r : K → List I) (A : Inputs)

theorem position_spec (e : ℕ) (hk : Recognizes (keys A) K)
    (hT : ∀ k, wordAt A.2 (encode k) = (r k).map encode) :
    Recognizes (position A e) (Σ k : K, Bool × Fin ((r k).length + e)) :=
  sigma_spec hk fun k => by
    rw [hT k, List.length_map]
    exact prod_spec bool_spec (fin_spec _)

theorem varCodeValid_spec (hi : Recognizes (letters A) I) (hk : Recognizes (keys A) K)
    (hT : ∀ k, wordAt A.2 (encode k) = (r k).map encode) :
    Recognizes (varCodeValid A) (Var I K r) := by
  have h := sum_spec hi (sum_spec hi (sum_spec (prod_spec hi hi) (sum_spec unit_spec
    (sum_spec bool_spec (sum_spec hi (sum_spec (position_spec r A 1 hk hT)
      (sum_spec unit_spec unit_spec)))))))
  exact transfer (varCode r) (fun _ => rfl) h

theorem conjCodeValid_spec (hi : Recognizes (letters A) I) (hk : Recognizes (keys A) K)
    (hT : ∀ k, wordAt A.2 (encode k) = (r k).map encode) :
    Recognizes (conjCodeValid A) (ConjIdx r) :=
  sum_spec hi (sum_spec (prod_spec hi bool_spec) (sum_spec (position_spec r A 0 hk hT) unit_spec))

theorem niceCodeValid_spec (hv : Recognizes (varCodeValid A) (Var I K r))
    (hc : Recognizes (conjCodeValid A) (ConjIdx r)) :
    Recognizes (niceCodeValid A) (NiceVar (Var I K r) (ConjIdx r)) :=
  transfer (niceCode _ _) (fun _ => rfl)
    (sum_spec hv (sum_spec hv (sum_spec hv (sum_spec hv (sum_spec unit_spec hc)))))

theorem finalVarValid_spec (hv : Recognizes (varCodeValid A) (Var I K r))
    (hc : Recognizes (conjCodeValid A) (ConjIdx r)) :
    Recognizes (finalVarValid A) (FinalVar (Var I K r) (ConjIdx r)) :=
  transfer (sixCode _ _) (fun _ => rfl)
    (sum_spec (niceCodeValid_spec r A hv hc) (prod_spec (sum_spec hv hc) (fin_spec 7)))

theorem finalRowValid_spec (hi : Recognizes (letters A) I)
    (hv : Recognizes (varCodeValid A) (Var I K r)) (hc : Recognizes (conjCodeValid A) (ConjIdx r)) :
    Recognizes (finalRowValid A) (FinalRow (Row I) (Var I K r) (ConjIdx r)) :=
  sum_spec (sum_spec (sum_spec (prod_spec hi hi) unit_spec) (sum_spec hv (sum_spec hv hc)))
    (prod_spec (sum_spec hv hc) (fin_spec 6))

end Exact

end Papers.LowTotalDegree.BCSHalting.BaseDynamicAlphabet
