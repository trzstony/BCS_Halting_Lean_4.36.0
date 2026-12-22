import NativeGeneralComparisonTypedTable

/-! A concrete packet-law entry point for the verified root model. Its
Fourier PMF is the exact list emitted by forTable, and its generator
labels are the exact NativeCodeExtras label table. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted
open CVYBase (Binary)
open CVYFullWordWalk (eval)
open HaltingLCSCodeView (Views Robust CombinedTest combinedLaw mixedLaw)
open HaltingLCSCodeRelations (prescribedCode)
open HaltingLCSKernelSampler (concreteConstant)
open NativeConcreteKernel (K)
open NativeCVYDrawTransport (Reparam)
open NativeCodeScopedTags (Catalogue)
open NativeCodeFourierTickets (Packet forTable)
open NativeCodeExtras (Input labels)
open NativeCVYOccurrenceLaw (expectation mass)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {e k m s l b : ℕ} (P : Vector (ZMod 2) (e+1))
variable [Fact (Irreducible (Modulus P))] [Fact (Modulus P).Monic]
  [Fact ((Modulus P).natDegree = e)]
variable {R : Type} [Fintype R] {V : Views k R}

local notation "F₀" => K P

def modelFromEmittedRows (c : Catalogue) (E : Input) (hc : E.2.length = c.length)
    (v : Fin l → Binary E.1) (μ : PMF (Fin l))
    (C : Chart F₀ s V) (T : Reparam F₀ k m) (p : PMF R) (input : Fin l → Fin k)
    (hrob : Robust V p (prescribedCode v) μ input (concreteConstant * concreteConstant))
    (loc : Fin k → Point F₀ m) (hm : 0 < m) (hs : 0 < s) (hb : s * 2 ^ (s - 1) ≤ b)
    (hqs : 3200 * (s + 1) ≤ Fintype.card F₀ ∨ 8 * (s + 1) * (s + 1)^2 ≤ Fintype.card F₀)
    (hqb : 3200 * (b + 1) ≤ Fintype.card F₀ ∨ 8 * (m + 1) * (b + 1)^2 ≤ Fintype.card F₀)
    (aCode : AQuestion F₀ k m s R ↪ ℕ) (bCode : BobQuestion F₀ k m s ↪ ℕ)
    (j : Fin E.2.length ↪ Named C m)
    (hJ : ∀ i, nameWire C aCode bCode (j i) = c.get (i.cast hc))
    (inputA : Fin l → Fin E.2.length) (input_eq : ∀ i, j (inputA i) = bitTag C m (input i))
    (label : Named C m → Binary E.1)
    (hLabel : ∀ a, labels E a = label (j a)) (hInput : ∀ i, labels E (inputA i) = v i)
    (ps : List Packet) (budget : CombinedTest V F₀ m s → ℕ)
    (hAdmit : ∀ u ∈ ps, 2^NativeCodeMaskDraws.totalWidth u.2.1 ≤ u.2.1.1)
    (hCover : ∀ w ∈ forTable ps, ∀ a ∈ w.1, a.1 ∈ c)
    (hCore : ∀ f : PacketCore → ℝ, expectation (ps.map (fun u => (getCore u,u.2.2.2))) f =
      bitRealExpect ((combinedLaw V p (mixedLaw V p input μ) loc hm hs).map
        (reparamCombined (V := V) P T))
          (fun t => f (typedPacketCore C aCode bCode (budget t) t)))
    (hValid : ∀ w ∈ (fourierLaw C ((combinedLaw V p (mixedLaw V p input μ) loc hm hs).map
      (reparamCombined (V := V) P T))).support,
      eval (fun a => Multiplicative.ofAdd (label a)) w = 1) :
    NativeStableRootCode.Model v μ := by
  let δ := (combinedLaw V p (mixedLaw V p input μ) loc hm hs).map
    (reparamCombined (V := V) P T)
  let ls := forTable ps
  have hCost := forTable_chart_word_cost C aCode bCode ps δ budget hCore hAdmit
  have ht : (ls.map (fun a => mass a.2)).sum = 1 := by
    simpa only [expectation,mul_one,realExpect_const,ls] using hCost (fun _ => 1)
  let d := (inputA μ.support_nonempty.choose).cast hc
  let r := ticketLaw ls ht
  let w := fun i : Fin ls.length => codeOrdinalWord c E hc d (ls.get i).1
  have hMap : (r.map w).map (renameWord j) = fourierLaw C δ :=
    active_tickets_pushforward c E hc ls ht (fourierDrawLaw C δ) (fourierWord C)
      (nameEmbedding C aCode bCode) j d hJ hCover hCost
  refine reparamPacketModel P E v μ C T p input hrob loc hm hs hb hqs hqb j inputA input_eq
    label hLabel hInput r w (ticketLaw_rational ls ht) ?_ hMap hValid
  intro i
  rw [show (w i).length = ((ls.get i).1).length from codeOrdinalWord_length c E hc d _]
  exact emitted_fourier_length ps (ls.get i) (List.get_mem ls i)

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.modelFromEmittedRows
