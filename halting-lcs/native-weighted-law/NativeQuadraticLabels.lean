import NativeQuadraticNativeBridge
import NativeQuadraticFiniteModel
import NativeQuadraticPrefixEncoding
import NativeQuadraticDimensions
import NativeQuadraticDense
import NativeWordBasis

namespace HaltingLCS.NativeQuadraticDense
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeQuadratic
open HaltingLCS.NativeRelatorSyntax

def codeIndex {n : ℕ} : Letter (Fin n) → ℕ
  | .old l => FourRelatorCompiler.generatorCode (nativeName l)
  | .a j => 10 + 2*n + j.toNat
  | .p i => 12 + 2*n + i.val
  | .h i j => 12 + 3*n + 2*i.val + j.toNat

theorem label_exact {m : ℕ} (g : Letter (Fin m)) :
    nativeLabel m (genCode g) = codeIndex g := by
  cases g with
  | old l =>
    cases l <;> simp [genCode, nativeName, nativeLabel, NativeRelatorSyntax.genCode,
      oldNativeLabel, FourRelatorCompiler.generatorCode, codeIndex]
  | _ => simp [nativeLabel, genCode, codeIndex]

private theorem nativeName_injective {n : ℕ} : Function.Injective (@nativeName n) := by
  intro a b h
  have hh := congrArg nativeOldName h
  simpa only [nativeOldName_nativeName] using hh

theorem codeIndex_lt {m : ℕ} (g : Letter (Fin m)) : codeIndex g < alphabetSize m := by
  cases g with
  | old l =>
    have h := FourRelatorCompiler.generatorCode_lt (nativeName l)
    simp [codeIndex,alphabetSize]
    omega
  | a j => cases j <;> simp [codeIndex,alphabetSize,Bool.toNat] <;> omega
  | p i => simp [codeIndex,alphabetSize]; omega
  | h i j => cases j <;> simp [codeIndex,alphabetSize,Bool.toNat] <;> omega

theorem codeIndex_injective (m : ℕ) : Function.Injective (@codeIndex m) := by
  intro a b h
  cases a with
  | old a =>
    have ha := FourRelatorCompiler.generatorCode_lt (nativeName a)
    cases b with
    | old b =>
      exact congrArg Letter.old (nativeName_injective
        (FourRelatorCompiler.generatorCode_injective m h))
    | a j => simp [codeIndex] at h; omega
    | p i => simp [codeIndex] at h; omega
    | h i j => simp [codeIndex] at h; omega
  | a j =>
    cases b with
    | old b =>
      have hb := FourRelatorCompiler.generatorCode_lt (nativeName b)
      simp [codeIndex] at h; omega
    | a k => cases j <;> cases k <;> simp [codeIndex,Bool.toNat] at h ⊢ <;> omega
    | p i => cases j <;> simp [codeIndex,Bool.toNat] at h <;> omega
    | h i k => cases j <;> simp [codeIndex,Bool.toNat] at h <;> omega
  | p i =>
    cases b with
    | old b =>
      have hb := FourRelatorCompiler.generatorCode_lt (nativeName b)
      simp [codeIndex] at h; omega
    | a j => cases j <;> simp [codeIndex,Bool.toNat] at h <;> omega
    | p k =>
      apply congrArg Letter.p
      apply Fin.ext
      simp [codeIndex] at h
      omega
    | h k j => simp [codeIndex] at h; omega
  | h i j =>
    cases b with
    | old b =>
      have hb := FourRelatorCompiler.generatorCode_lt (nativeName b)
      simp [codeIndex] at h; omega
    | a k => cases k <;> simp [codeIndex,Bool.toNat] at h <;> omega
    | p k => simp [codeIndex] at h; omega
    | h k l =>
      cases j <;> cases l <;> simp [codeIndex,Bool.toNat] at h ⊢
      all_goals try omega
      all_goals apply Fin.ext <;> omega

noncomputable def tileEquiv (m : ℕ) : Letter (Fin m) ≃ Fin (alphabetSize m) :=
  Equiv.ofBijective (fun g => ⟨codeIndex g, codeIndex_lt g⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ h => codeIndex_injective m (congrArg Fin.val h), ?_⟩
    calc
      _ = 5 * m + 12 := by rw [alphabet_count,Fintype.card_fin]
      _ = alphabetSize m := by simp [alphabetSize]; omega
      _ = _ := by rw [← Nat.card_eq_fintype_card,Nat.card_fin])

end HaltingLCS.NativeQuadraticDense

#print axioms HaltingLCS.NativeQuadraticDense.tileEquiv
