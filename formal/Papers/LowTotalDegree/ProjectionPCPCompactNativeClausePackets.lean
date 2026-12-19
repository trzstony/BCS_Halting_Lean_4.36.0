module

public import Papers.LowTotalDegree.ProjectionPCPCompactNativeModel
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCandidateExact
import Mathlib.Tactic

/-! The original numerical clauses, in their literal order, compiled
to outer point packets and the unchanged literal signs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeClausePackets

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity SAT
open ProjectionPCPClause ProjectionPCPFieldFromFormula
open ProjectionPCPCompactCNF ProjectionPCPCompactGame ProjectionPCPCompactNativeGrid
open ProjectionPCPCompactNativeModel
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeCodec
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeLineCandidateExact

abbrev Target := PointWords × Bool
abbrev Targets := List Target

def targetEncoding : Target ↪ List Bool := encPair pointWordsEncoding encBool

def nativeLiteral (p : CNF ℕ × Literal ℕ) : Target :=
  (nativeVariableGrid (p.1, p.2.1), p.2.2)

def literalInputEncoding : (CNF ℕ × Literal ℕ) ↪ List Bool :=
  encPair encCNF (encPair encNat encBool)

theorem nativeLiteral_polytime :
    ComputableInPolyTime nativeLiteral literalInputEncoding targetEncoding := by
  have hg : ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => (p.1, p.2.1))
      literalInputEncoding ProjectionPCPCompactNativeRank.rankEncoding := by
    unfold literalInputEncoding ProjectionPCPCompactNativeRank.rankEncoding
    fun_prop
  have hs : ComputableInPolyTime (fun p : CNF ℕ × Literal ℕ => p.2.2)
      literalInputEncoding encBool := by unfold literalInputEncoding; fun_prop
  exact (nativeVariableGrid_polytime.comp hg).prod hs

def nativeClause (p : CNF ℕ × Clause ℕ) : Targets :=
  p.2.map (fun a => nativeLiteral (p.1, a))

def clauseInputEncoding : (CNF ℕ × Clause ℕ) ↪ List Bool :=
  encPair encCNF (encList (encPair encNat encBool))

theorem nativeClause_polytime :
    ComputableInPolyTime nativeClause clauseInputEncoding (encList targetEncoding) := by
  unfold nativeClause
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
  apply nativeLiteral_polytime.comp
  unfold literalInputEncoding
  fun_prop

def nativeClauses (φ : CNF ℕ) : List Targets := φ.map (fun c => nativeClause (φ, c))

theorem nativeClauses_polytime :
    ComputableInPolyTime nativeClauses encCNF (encList (encList targetEncoding)) := by
  unfold nativeClauses
  have h : ComputableInPolyTime (fun φ : CNF ℕ => φ) encCNF
      (encList (encList (encPair encNat encBool))) := .id'
  exact ComputableInPolyTime.mapWithInput h nativeClause_polytime

variable (φ : CNF ℕ) (hφ : 0 < φ.length)
variable (v : Vector (ZMod 2) (fieldBits (size φ) + 1))
variable (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))

def compactLiteral (a : Literal (Variable φ)) : Target :=
  (encodePoint v hm hd (nativeFieldGrid φ hφ v hm hd ∘ nativePlace φ hφ a.1), a.2)

theorem nativeLiteral_exact (a : Literal ℕ) :
    nativeLiteral (φ, a) = compactLiteral φ hφ v hm hd (compress φ a.1, a.2) :=
  Prod.ext (nativeVariableGrid_exact φ hφ v hm hd a.1) rfl

theorem nativeClauses_relabel :
    nativeClauses φ = (formula φ).map (List.map (compactLiteral φ hφ v hm hd)) := by
  unfold nativeClauses formula CNF.relabel nativeClause Clause.relabel
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro c _
  apply List.map_congr_left
  intro a _
  exact nativeLiteral_exact φ hφ v hm hd a

variable (h₃ : ∀ c ∈ φ, c.length = 3)

theorem nativeClauses_exact :
    nativeClauses φ = List.ofFn (fun j : Fin (formula φ).length => List.ofFn (fun i : Fin 3 =>
      (encodePoint v hm hd ((config φ v hm hd hφ h₃).clausePoints j i),
        formulaSigns (formula φ) (width φ h₃) j i))) := by
  calc
    nativeClauses φ = (formula φ).map (List.map (compactLiteral φ hφ v hm hd)) :=
      nativeClauses_relabel φ hφ v hm hd
    _ = (List.ofFn (fun j => List.ofFn (table (formula φ) (width φ h₃) j))).map
        (List.map (compactLiteral φ hφ v hm hd)) :=
      congrArg (List.map (List.map (compactLiteral φ hφ v hm hd)))
        (table_list (formula φ) (width φ h₃)).symm
    _ = _ := by
      simp only [List.map_ofFn, Function.comp_def]
      rfl

end Papers.LowTotalDegree.ProjectionPCPCompactNativeClausePackets
