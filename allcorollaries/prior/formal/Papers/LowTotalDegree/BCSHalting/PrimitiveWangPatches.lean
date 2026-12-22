module

public import Papers.LowTotalDegree.BCSHalting.WangPatchCompiler
public import Papers.LowTotalDegree.BCSHalting.PrecisionGateComputability
import Mathlib.Tactic

/-! The local-predicate-to-Wang compiler runs by primitive recursion on
natural patch codes, including a variable number of site labels. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveWangPatches

open Primrec
open PrecisionGateComputability (filter_rec)

abbrev Row := ℕ × ℕ × ℕ
abbrev Patch := Row × Row

def asNat {k : ℕ} (p : WangPatchCompiler.Patch k) : Patch :=
  ((p.1.1.val, p.1.2.1.val, p.1.2.2.val), (p.2.1.val, p.2.2.1.val, p.2.2.2.val))

def codeEquiv : Wang.WangTile ≃ (ℕ × ℕ × ℕ × ℕ) where
  toFun t := (t.n, t.s, t.e, t.w)
  invFun a := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv a := by rcases a with ⟨a, b, c, d⟩; rfl

instance : Primcodable Wang.WangTile := Primcodable.ofEquiv (ℕ × ℕ × ℕ × ℕ) codeEquiv

def rawTile (p : Patch) : Wang.WangTile :=
  ⟨Encodable.encode p.2, Encodable.encode p.1, Encodable.encode (p.1.2, p.2.2),
    Encodable.encode ((p.1.1, p.1.2.1), (p.2.1, p.2.2.1))⟩

theorem rawTile_eq {k : ℕ} (p : WangPatchCompiler.Patch k) :
    rawTile (asNat p) = WangPatchCompiler.tile p := rfl

theorem product_rec {A B : Type} [Primcodable A] [Primcodable B] :
    Primrec₂ (@WangPatchCompiler.product A B) :=
  list_flatMap fst (to₂ <| list_map (snd.comp fst) ((snd.comp fst).pair snd).to₂)

private theorem product_map {A B C D : Type} (f : A → C) (g : B → D) (l : List A) (r : List B) :
    (WangPatchCompiler.product l r).map (Prod.map f g) =
      WangPatchCompiler.product (l.map f) (r.map g) := by
  simp only [WangPatchCompiler.product, List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def, Prod.map_apply]

def rawPatches (k : ℕ) : List Patch :=
  let a := List.range k
  let row := WangPatchCompiler.product a (WangPatchCompiler.product a a)
  WangPatchCompiler.product row row

private theorem finiteRange_eq (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.range_succ_eq_map, ← ih,
      List.map_map]
    rfl

theorem rawPatches_eq (k : ℕ) :
    (WangPatchCompiler.allPatches k).map asNat = rawPatches k := by
  change (WangPatchCompiler.product
    (WangPatchCompiler.product (List.finRange k)
      (WangPatchCompiler.product (List.finRange k) (List.finRange k)))
    (WangPatchCompiler.product (List.finRange k)
      (WangPatchCompiler.product (List.finRange k) (List.finRange k)))).map
        (Prod.map (Prod.map Fin.val (Prod.map Fin.val Fin.val))
          (Prod.map Fin.val (Prod.map Fin.val Fin.val))) = _
  simp only [product_map, finiteRange_eq, rawPatches]

theorem rawPatches_rec : Primrec rawPatches := by
  have hrow : Primrec fun k => WangPatchCompiler.product (List.range k)
      (WangPatchCompiler.product (List.range k) (List.range k)) :=
    product_rec.comp list_range (product_rec.comp list_range list_range)
  exact product_rec.comp hrow hrow

theorem rawTile_rec : Primrec rawTile := by
  have hKey : Primrec fun p => codeEquiv (rawTile p) :=
    (Primrec.encode.comp snd).pair ((Primrec.encode.comp fst).pair
      ((Primrec.encode.comp ((snd.comp fst).pair (snd.comp snd))).pair
        (Primrec.encode.comp (((fst.comp fst).pair (fst.comp (snd.comp fst))).pair
          ((fst.comp snd).pair (fst.comp (snd.comp snd)))))))
  exact ((Primrec.of_equiv_symm_iff codeEquiv).mpr hKey).of_eq
    (fun p => codeEquiv.symm_apply_apply (rawTile p))

def rawCompile (k : ℕ) (ok : Patch → Bool) : Wang.TileSet :=
  ((rawPatches k).filter ok).map rawTile

theorem rawCompile_eq {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool)
    (okRaw : Patch → Bool) (h : ∀ p, okRaw (asNat p) = ok p) :
    rawCompile k okRaw = WangPatchCompiler.compile ok := by
  rw [rawCompile, ← rawPatches_eq, List.filter_map, List.map_map]
  have h₁ : okRaw ∘ (asNat (k := k)) = ok := funext h
  rw [h₁]
  simp only [Function.comp_def, rawTile_eq, WangPatchCompiler.compile, WangPatchCompiler.allowed]

theorem rawCompile_rec {A : Type} [Primcodable A] (k : A → ℕ) (ok : A → Patch → Bool)
    (hk : Primrec k) (ho : Primrec₂ ok) :
    Primrec fun a => rawCompile (k a) (ok a) :=
  list_map (filter_rec _ _ (rawPatches_rec.comp hk) ho) (rawTile_rec.comp snd).to₂

end Papers.LowTotalDegree.BCSHalting.PrimitiveWangPatches
