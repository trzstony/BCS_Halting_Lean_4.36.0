module

public import Papers.LowTotalDegree.TupleNativeDrawSeed
import Mathlib.Tactic

/-! Uniform fixed-size random tapes reindex the original joint draw exactly;
the native sampler does not enumerate or resample the field. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram Finset DiagonalSampling EndToEnd

abbrev NativeUniformTape (n : ℕ) := {w : List Bool // w.length = n}

def nativeUniformTapeEquiv (n : ℕ) : (Fin n → Bool) ≃ NativeUniformTape n where
  toFun f := ⟨List.ofFn f, by simp⟩
  invFun w i := w.val[i.val]'(by rw [w.property]; exact i.isLt)
  left_inv f := by funext i; simp
  right_inv w := by
    apply Subtype.ext
    apply List.ext_getElem (by simp [w.property])
    intro i hi hj
    simp

noncomputable instance (n : ℕ) : Fintype (NativeUniformTape n) :=
  Fintype.ofEquiv (Fin n → Bool) (nativeUniformTapeEquiv n)

/-- This is the literal concatenation order: tag, u, v, z. -/
def nativeDrawIndexEquiv (k h e : ℕ) :
    FiveSeedIndex (Fin k) (Fin e) h ≃ Fin (3 + (k + (h*e + h*e))) :=
  (Equiv.sumCongr (Equiv.refl (Fin 3))
    ((Equiv.sumCongr (Equiv.refl (Fin k))
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv)
    ).trans finSumFinEquiv

def nativeUniformSeedEquiv (k h e : ℕ) :
    BinaryWord (FiveSeedIndex (Fin k) (Fin e) h) ≃ NativeUniformTape (3 + (k + (h*e + h*e))) :=
  ((nativeDrawIndexEquiv k h e).arrowCongr boolBinary.symm).trans (nativeUniformTapeEquiv _)

private theorem nativeFlattenSum {α : Type} {a b : ℕ} (f : Fin a ⊕ Fin b → α) :
    List.ofFn (fun i => f (finSumFinEquiv.symm i)) =
      List.ofFn (fun i => f (Sum.inl i)) ++ List.ofFn (fun i => f (Sum.inr i)) := by
  rw [List.ofFn_add]
  simp only [finSumFinEquiv_symm_apply_natAdd, List.append_cancel_right_eq, List.ofFn_inj]
  funext i
  change f (finSumFinEquiv.symm (Fin.castAdd b i)) = f (Sum.inl i)
  simp

private theorem nativeFlattenSumEquiv {α I J : Type} {a b : ℕ}
    (e₁ : I ≃ Fin a) (e₂ : J ≃ Fin b) (f : I ⊕ J → α) :
    List.ofFn (fun i => f (((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv).symm i)) =
      List.ofFn (fun i => f (Sum.inl (e₁.symm i))) ++
        List.ofFn (fun i => f (Sum.inr (e₂.symm i))) := by
  change List.ofFn (fun i => f (Equiv.sumCongr e₁.symm e₂.symm (finSumFinEquiv.symm i))) = _
  rw [nativeFlattenSum (fun x => f ((Equiv.sumCongr e₁.symm e₂.symm) x))]
  rfl

private theorem nativeFlattenPointBits {h e : ℕ} (w : Fin h × Fin e → ZMod 2) :
    List.ofFn (fun i => nativeFieldBit (w (finProdFinEquiv.symm i))) =
      nativeBoolPacket (binaryCoefficientPacket (fun i => Vector.ofFn (fun j => w (i,j)))) := by
  simp only [nativeBoolPacket, binaryCoefficientPacket, List.map_ofFn, Function.comp_def]
  congr 1
  funext i
  let p := finProdFinEquiv.symm i
  change nativeFieldBit (w p) = nativeFieldBit ((Vector.ofFn (fun j => w (p.1,j))).get p.2)
  rw [show (Vector.ofFn (fun j => w (p.1,j))).get p.2 = w (p.1,p.2) from
    Vector.getElem_ofFn p.2.isLt]

/-- At the tape boundary the uniform seed is exactly the concatenation of
the four original registers, including row-major field coefficients. -/
theorem nativeUniformSeedEquiv_word {k h e : ℕ}
    (w : BinaryWord (FiveSeedIndex (Fin k) (Fin e) h)) :
    ((nativeUniformSeedEquiv k h e) w).val =
      nativeBoolPacket (List.ofFn (w ∘ Sum.inl) ++ List.ofFn (fun i => w (.inr (.inl i))) ++
        binaryCoefficientPacket (fun i => Vector.ofFn (fun j => w (.inr (.inr (.inl (i,j)))))) ++
        binaryCoefficientPacket
          (fun i => Vector.ofFn (fun j => w (.inr (.inr (.inr (i,j))))))) := by
  let f (x : FiveSeedIndex (Fin k) (Fin e) h) := nativeFieldBit (w x)
  change List.ofFn (fun i => f ((nativeDrawIndexEquiv k h e).symm i)) = _
  unfold nativeDrawIndexEquiv
  rw [nativeFlattenSumEquiv _ _ f]
  rw [nativeFlattenSumEquiv _ _ (fun x => f (Sum.inr x))]
  rw [nativeFlattenSumEquiv _ _ (fun x => f (Sum.inr (Sum.inr x)))]
  simp only [Equiv.refl_symm, Equiv.refl_apply, f]
  rw [nativeFlattenPointBits (fun i => w (Sum.inr (Sum.inr (Sum.inl i)))),
    nativeFlattenPointBits (fun i => w (Sum.inr (Sum.inr (Sum.inr i))))]
  simp [nativeBoolPacket, List.append_assoc, Function.comp_def]

variable {m : Fin 5 → ℕ} {s k : ℕ}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "Seed" => BinaryWord (FiveSeedIndex (Fin k) (Fin E) h)
local notation "Raw" => NativeUniformTape (3 + (k + (h*E + h*E)))

def nativeTypedDrawResult (u : Fin k → ZMod 2) (z v : Fin h → Bits) (t : Fin 8) :
    NativeSampledDraw :=
  (nativeBoolPacket (List.ofFn u),t.val,List.ofFn (fun i => residueBoolWord (z i)),
    List.ofFn (fun i => residueBoolWord (v i)))

theorem nativeParseDrawSeed_actual (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus) (w : Seed) :
    let _ := searchedExecutableBinaryField h s modulus hm
    let _ := searchedBinaryCharacteristic h s modulus hm
    let _ := ZMod.algebra Bits 2
    let q := fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm) w
    nativeParseDrawSeed ((k,h,E),((nativeUniformSeedEquiv k h E) w).val) =
      some (nativeTypedDrawResult (m := m) (s := s) q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  let e := searchedBinaryLinear h s modulus hm
  let q := fiveSeedDrawEquiv e w
  change nativeParseDrawSeed ((k,h,E),((nativeUniformSeedEquiv k h E) w).val) =
    some (nativeTypedDrawResult (m := m) (s := s) q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hw : nativeDrawSeedWord q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ((nativeUniformSeedEquiv k h E) w).val := by
    rw [nativeUniformSeedEquiv_word]
    have hu : q.1 = fun i => w (.inr (.inl i)) := rfl
    have hv : q.2.2.1 = fun i => Vector.ofFn (fun j => w (.inr (.inr (.inl (i,j))))) := rfl
    have hz : q.2.1 = fun i => Vector.ofFn (fun j => w (.inr (.inr (.inr (i,j))))) := rfl
    have ht : eightTagBits q.2.2.2 = w ∘ Sum.inl :=
      eightTagBits.apply_symm_apply (w ∘ Sum.inl)
    rw [nativeDrawSeedWord, hu, hv, hz, ht]
  rw [← hw, nativeParseDrawSeed_encode]
  rfl

/-- Exact probability transport from uniform raw tapes to the manuscript's
joint independent draw of the source seed, point, direction and tag. -/
theorem nativeParseDrawSeed_uniform (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus) (f : Option NativeSampledDraw → ℝ) :
    let _ := searchedExecutableBinaryField h s modulus hm
    let _ := searchedBinaryCharacteristic h s modulus hm
    let _ := ZMod.algebra Bits 2
    (avg univ (fun w : Raw => f (nativeParseDrawSeed ((k,h,E),w.val)))) =
      avg univ (fun q : FiveDraw (BinaryWord (Fin k)) Bits h =>
        f (some (nativeTypedDrawResult (m := m) (s := s) q.1 q.2.1 q.2.2.1 q.2.2.2))) := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let _ := searchedBinaryCharacteristic h s modulus hm
  let _ := ZMod.algebra Bits 2
  rw [← scheduler_uniform_equiv (nativeUniformSeedEquiv k h E)]
  simp_rw [nativeParseDrawSeed_actual modulus hm]
  let e : Seed ≃ FiveDraw (BinaryWord (Fin k)) Bits h :=
    fiveSeedDrawEquiv (searchedBinaryLinear h s modulus hm)
  exact scheduler_uniform_equiv e (fun q : FiveDraw (BinaryWord (Fin k)) Bits h =>
    f (some (nativeTypedDrawResult (m := m) (s := s) q.1 q.2.1 q.2.2.1 q.2.2.2)))

end Papers.LowTotalDegree.Tuple
