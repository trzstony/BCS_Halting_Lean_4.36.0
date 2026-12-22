import NativeActualPairedCoordinates
import NativeActualPairedRootCode

/-! Factor the last assembly through the actual comparison model's
catalogue equivalence. Only raw emission projections are used here. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option profiler true
set_option maxHeartbeats 125000
set_option maxErrors 4
set_option maxRecDepth 4500
namespace HaltingLCS.NativeActualPairedChartJoin

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeActualRootPackets (RawInput)
open NativeBasisParametricJoint NativeHaltingLCSSpecification
open NativeActualPairedInputs NativeActualPairedCoordinates
open NativeActualRootHonestLinear (label)
open NativeStableRootCode (Model)
open NativeActualPairedRootCode (pairedRootPacket packetLabels pairedInputTag
  FourierOccurrences chartWordEquiv pairedCodeWireOfCharts pairedCodeWireOfCharts_apply
  pairedRootCodeCertificate_of_occurrences)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open NativeCodeScopedTags (identify)
open LiteralTests (Root firstInclude)
open NativeLiteralBasisBridge (CorrectRows firstWidth count)
open NativeActualRootPackets (tiles register register_spec marks)
open NativeCoefficientRows (Row)
open NativeWordArrays (words)

noncomputable section

attribute [local irreducible] NativeActualRootPackets.tiles NativeActualRootPackets.register
  pairedRootPacket rootInput installation
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)

local notation "Q₀" => Root manuscriptRank manuscriptRank_gt

variable (root : ∀ q : Q₀, Model (label (rootInput eq es p q)) (μroot eq es p q))

private abbrev InstalledModels {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    (R : RowRegistry T r hr)
    {n l : Root r hr → ℕ}
    {v : ∀ q, Fin (l q) → CVYBase.Binary (n q)}
    {μ : ∀ q, PMF (Fin (l q))}
    (C : ∀ q, Model (v q) (μ q))
    (hw : ∀ q, l q = (rowPairRegistry R).width q)
    (J : ∀ q, NativeStableRootCode.Installation (C q) (codeVector (rowPairRegistry R) q)
      ((rowPairRegistry R).law q) (hw q)) :=
  fun q => (J q).model

private abbrev rootInstallations (q : Q₀) :=
  installation eq es p q (root q)

abbrev installed : PairedModels eq es p :=
  InstalledModels (pairedRowRegistry eq es p) root (label_count_eq eq es p)
    (rootInstallations eq es p root)

local notation "Model₀" q => root q
local notation "Packet₀" q => pairedRootPacket eq es p q
local notation "Mods" => installed eq es p root
local notation "Reg₀" => (pairedLiteralLaw eq es p Mods).registry

local notation "InstalledReg" => installModels (pairedRowRegistry eq es p) Mods

private theorem literal_registry
    (T : Wang.TileSet) (rs : List Row)
    (hw : ∀ x ∈ rs, x.length = firstWidth T) (he : CorrectRows T rs)
    (mark : Row) (hm : mark.length = (words 16 (count T)).length)
    (ms : Finset (Fin T.length))
    (hmark : NativeCoefficientProduct.interpret (NativeWordBasis.generatorEquiv T.length) 16 mark =
      firstInclude T (DetectingSupport.literalMarker ms))
    (models : let R := rowPairRegistry (actualRowRegistry T rs hw he mark hm)
      ∀ q : Root manuscriptRank manuscriptRank_gt, Model (codeVector R q) (R.law q)) :
    (actualNativeLiteralLaw T rs hw he mark hm ms hmark models).registry =
      installModels (actualRowRegistry T rs hw he mark hm) models := rfl

private theorem registry_eq : Reg₀ = InstalledReg :=
  literal_registry (tiles eq es p) (register eq es p).1.2
    (register_spec eq es p).width_eq (register_spec eq es p).rows_correct
    (register eq es p).2 (register_spec eq es p).mark_width (marks eq es p)
    (register_spec eq es p).mark_correct Mods

private def inInstalledRegistry {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    (R : RowRegistry T r hr)
    (models : ∀ q : Root r hr, Model (codeVector (rowPairRegistry R) q) ((rowPairRegistry R).law q))
    (q : Root r hr) {A : Type} (f : A ≃ (models q).Gen) :
    A ≃ CodeGen (installModels R models) q := f

private theorem inInstalledLaw {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    (R : RowRegistry T r hr)
    (models : ∀ q : Root r hr, Model (codeVector (rowPairRegistry R) q) ((rowPairRegistry R).law q))
    (q : Root r hr) :
    additiveLaw (installModels R models) q = (models q).relatorLaw := rfl

private theorem inInstalledDesignated {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    (R : RowRegistry T r hr)
    (models : ∀ q : Root r hr, Model (codeVector (rowPairRegistry R) q) ((rowPairRegistry R).law q))
    (q : Root r hr) (i : Fin ((rowPairRegistry R).width q)) :
    (models q).designated i = codeDesignated (installModels R models) q i := rfl

private theorem registryWidth {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {D : PairRegistry T r hr} (R : RowRegistry T r hr)
    (models : ∀ q : Root r hr, Model (codeVector (rowPairRegistry R) q) ((rowPairRegistry R).law q))
    (h : D = installModels R models) (q : Root r hr) :
    D.width q = (rowPairRegistry R).width q := by
  subst D
  rfl

theorem labelCount_registry (q : Q₀) :
    (NativeRootKernelChecks.labels (rootInput eq es p q)).length = (Reg₀).width q :=
  (label_count_eq eq es p q).trans
    (registryWidth (pairedRowRegistry eq es p) Mods (registry_eq eq es p root) q).symm

private def registryGen {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {D D' : PairRegistry T r hr} (h : D = D') (q : Root r hr) :
    CodeGen D q ≃ CodeGen D' q :=
  Equiv.cast (congrArg (fun R => CodeGen R q) h)

private def mapWord {A B : Type} (f : A → B) : List (A × Bool) → List (B × Bool) :=
  List.map fun a => (f a.1,a.2)

private theorem mapWord_map {A B C : Type} (L : PMF (List (A × Bool)))
    (f : A → B) (g : B → C) :
    (L.map (mapWord f)).map (mapWord g) = L.map (mapWord (g ∘ f)) := by
  rw [PMF.map_comp]
  apply congrArg (fun j => L.map j)
  funext w
  exact List.map_map

private theorem registryLaw {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {D D' : PairRegistry T r hr} (h : D = D') (q : Root r hr) :
    additiveLaw D q = (additiveLaw D' q).map (mapWord (registryGen h q).symm) := by
  subst D'
  change additiveLaw D q = (additiveLaw D q).map (List.map (fun a => (a.1,a.2)))
  rw [show (fun a : CodeGen D q × Bool => (a.1,a.2)) = id from funext Prod.eta,
    List.map_id_fun, PMF.map_id]

private theorem registryDesignated {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {D D' : PairRegistry T r hr} (h : D = D') (q : Root r hr)
    (i : Fin (D.width q)) :
    (registryGen h q).symm
      (codeDesignated D' q (i.cast (congrArg (fun R => R.width q) h))) =
      codeDesignated D q i := by
  subst D'
  rfl

private theorem registryModelLaw {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {D : PairRegistry T r hr} (R : RowRegistry T r hr)
    (models : ∀ q : Root r hr, Model (codeVector (rowPairRegistry R) q) ((rowPairRegistry R).law q))
    (h : D = installModels R models) (q : Root r hr) {B : Type}
    (L : PMF (List (B × Bool))) (f : B ≃ (models q).Gen)
    (hf : (models q).relatorLaw = L.map (mapWord f)) :
    additiveLaw D q = L.map
      (mapWord ((inInstalledRegistry R models q f).trans (registryGen h q).symm)) := by
  let g := (registryGen h q).symm
  calc
    additiveLaw D q = (additiveLaw (installModels R models) q).map (mapWord g) :=
      registryLaw h q
    _ = ((models q).relatorLaw).map (mapWord g) :=
      congrArg (fun l => l.map (mapWord g)) (inInstalledLaw R models q)
    _ = (L.map (mapWord f)).map (mapWord g) := congrArg (fun l => l.map (mapWord g)) hf
    _ = _ := mapWord_map L (inInstalledRegistry R models q f) g

private theorem registryModelDesignated {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {D : PairRegistry T r hr} (R : RowRegistry T r hr)
    (models : ∀ q : Root r hr, Model (codeVector (rowPairRegistry R) q) ((rowPairRegistry R).law q))
    (h : D = installModels R models) (q : Root r hr) {B : Type} (f : B ≃ (models q).Gen)
    (i : Fin (D.width q)) (a : B)
    (ha : f a = (models q).designated (i.cast (registryWidth R models h q))) :
    (inInstalledRegistry R models q f).trans (registryGen h q).symm a = codeDesignated D q i := by
  subst D
  exact ha

private structure RegistryProjection {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {n l : ℕ} {v : Fin l → CVYBase.Binary n} {μ : PMF (Fin l)}
    (C : Model v μ) (D : PairRegistry T r hr) (q : Root r hr) (hw : l = D.width q) where
  gen : C.Gen ≃ CodeGen D q
  law : additiveLaw D q = C.relatorLaw.map (mapWord gen)
  designated : ∀ i : Fin (D.width q), gen (C.designated (i.cast hw.symm)) = codeDesignated D q i

private theorem installationLaw_mapWord {n l n' l' : ℕ}
    {v : Fin l → CVYBase.Binary n} {μ : PMF (Fin l)}
    {v' : Fin l' → CVYBase.Binary n'} {μ' : PMF (Fin l')}
    {C : Model v μ} {h : l = l'}
    (J : NativeStableRootCode.Installation C v' μ' h) :
    J.model.relatorLaw = C.relatorLaw.map (mapWord J.toGen) := J.law

private def projectRegistry {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    (R : RowRegistry T r hr) {D : PairRegistry T r hr}
    {n l : Root r hr → ℕ}
    {v : ∀ q, Fin (l q) → CVYBase.Binary (n q)}
    {μ : ∀ q, PMF (Fin (l q))}
    (C : ∀ q, Model (v q) (μ q))
    (hw : ∀ q, l q = (rowPairRegistry R).width q)
    (J : ∀ q, NativeStableRootCode.Installation (C q) (codeVector (rowPairRegistry R) q)
      ((rowPairRegistry R).law q) (hw q))
    (h : D = installModels R (InstalledModels R C hw J)) (q : Root r hr) :
    RegistryProjection (C q) D q ((hw q).trans (registryWidth R (InstalledModels R C hw J) h q).symm) where
  gen := (inInstalledRegistry R (InstalledModels R C hw J) q (J q).toGen).trans (registryGen h q).symm
  law := registryModelLaw R (InstalledModels R C hw J) h q (C q).relatorLaw
    (J q).toGen (installationLaw_mapWord (J q))
  designated := fun i =>
    registryModelDesignated R (InstalledModels R C hw J) h q (J q).toGen i _
      ((J q).designated (i.cast (registryWidth R (InstalledModels R C hw J) h q)))

private def modelProjection (q : Q₀) :
    RegistryProjection (root q) Reg₀ q (labelCount_registry eq es p root q) :=
  projectRegistry (pairedRowRegistry eq es p) root (label_count_eq eq es p)
    (rootInstallations eq es p root) (registry_eq eq es p root) q

abbrev modelGen (q : Q₀) : (root q).Gen ≃ CodeGen Reg₀ q :=
  (modelProjection eq es p root q).gen

variable (e : ∀ q : Root manuscriptRank manuscriptRank_gt,
  Generator (packetLabels (pairedRootPacket eq es p q)) ≃ (root q).Gen)

private theorem lawThroughChart {A B C : Type}
    (L : PMF (List (A × Bool))) (M : PMF (List (B × Bool))) (N : PMF (List (C × Bool)))
    (f : A ≃ B) (g : B ≃ C)
    (h : M = L.map (List.map (fun a => (f a.1,a.2)))) (j : N = M.map (mapWord g)) :
    N = L.map (mapWord (f.trans g)) :=
  j.trans ((congrArg (fun z => z.map (mapWord g)) h).trans (mapWord_map L f g))

private theorem chartWord_map {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {marks : Finset (Fin T.length)} (P : NativeCodeJoinedEmitter.RootPacket)
    (A : NativeLiteralLaw T r hr marks) (q : Root r hr)
    (f : Generator (packetLabels P) ≃ CodeGen A.registry q) :
    (chartWordEquiv P A q f : List (Generator (packetLabels P) × Bool) →
      List (CodeGen A.registry q × Bool)) = mapWord f := rfl

private theorem joinedLawGeneric {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {marks : Finset (Fin T.length)} (P : NativeCodeJoinedEmitter.RootPacket)
    (A : NativeLiteralLaw T r hr marks) (q : Root r hr) (F : FourierOccurrences P)
    {B : Type} (M : PMF (List (B × Bool)))
    (e : Generator (packetLabels P) ≃ B) (k : B ≃ CodeGen A.registry q)
    (h : M = (F.completed P).map (List.map fun a => (e a.1,a.2)))
    (hk : additiveLaw A.registry q = M.map (mapWord k)) :
    additiveLaw A.registry q = (F.completed P).map (chartWordEquiv P A q (e.trans k)) :=
  (lawThroughChart (F.completed P) M (additiveLaw A.registry q) e k h hk).trans
    (congrArg (fun j => (F.completed P).map j) (chartWord_map P A q (e.trans k)).symm)

private def ChartConclusion {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {ms : Finset (Fin T.length)} (P : NativeCodeJoinedEmitter.RootPacket)
    (A : NativeLiteralLaw T r hr ms) (q : Root r hr) (F : FourierOccurrences P)
    (f : Generator (packetLabels P) ≃ CodeGen A.registry q) : Prop :=
  additiveLaw A.registry q = (F.completed P).map (chartWordEquiv P A q f)

private structure ChartProjection {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {ms : Finset (Fin T.length)} (P : NativeCodeJoinedEmitter.RootPacket)
    (A : NativeLiteralLaw T r hr ms) (q : Root r hr) {B : Type} (M : PMF (List (B × Bool)))
    (e : Generator (packetLabels P) ≃ B) (k : B ≃ CodeGen A.registry q) where
  equiv : Generator (packetLabels P) ≃ CodeGen A.registry q
  equiv_eq : equiv = e.trans k
  law : ∀ F : FourierOccurrences P,
    M = (F.completed P).map (List.map (fun a => (e a.1,a.2))) →
    ChartConclusion P A q F equiv

private noncomputable opaque packChart {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    {ms : Finset (Fin T.length)} (P : NativeCodeJoinedEmitter.RootPacket)
    (A : NativeLiteralLaw T r hr ms) (q : Root r hr)
    {n l : ℕ} {v : Fin l → CVYBase.Binary n} {μ : PMF (Fin l)}
    {C : Model v μ} {hw : l = A.registry.width q}
    (J : RegistryProjection C A.registry q hw) (e : Generator (packetLabels P) ≃ C.Gen) :
    ChartProjection P A q C.relatorLaw e J.gen :=
  ⟨e.trans J.gen,rfl,fun F h => joinedLawGeneric P A q F C.relatorLaw e J.gen h J.law⟩

private noncomputable opaque rootChartProjection (q : Q₀) :
    ChartProjection (Packet₀ q) (pairedLiteralLaw eq es p Mods) q
      (Model₀ q).relatorLaw (e q) (modelGen eq es p root q) :=
  packChart (Packet₀ q) (pairedLiteralLaw eq es p Mods) q
    (modelProjection eq es p root q) (e q)

abbrev chart (q : Q₀) : Generator (packetLabels (Packet₀ q)) ≃ CodeGen Reg₀ q :=
  (rootChartProjection eq es p root e q).equiv

theorem chart_eq (q : Q₀) :
    chart eq es p root e q = (e q).trans (modelGen eq es p root q) :=
  (rootChartProjection eq es p root e q).equiv_eq

abbrev wire : PairedCodeWire eq es p Mods :=
  pairedCodeWireOfCharts eq es p Mods (chart eq es p root e)

theorem joined_law (q : Q₀) (F : FourierOccurrences (Packet₀ q))
    (h : (Model₀ q).relatorLaw =
      (F.completed (Packet₀ q)).map
        (List.map (fun a => (e q a.1,a.2)))) :
    ChartConclusion (Packet₀ q) (pairedLiteralLaw eq es p Mods) q F (chart eq es p root e q) :=
  (rootChartProjection eq es p root e q).law F h

private theorem joinedDesignatedGeneric {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    (P : NativeCodeJoinedEmitter.RootPacket) (D : PairRegistry T r hr) (q : Root r hr)
    {B : Type} (e : Generator (packetLabels P) ≃ B) (k : B ≃ CodeGen D q)
    (c : Generator (packetLabels P) ≃ CodeGen D q) (hc : c = e.trans k)
    (wire : CodeGen D q → NativeCodeScopedTags.Raw) (x : B) (i : Fin (D.width q))
    (tag : NativeCodeScopedTags.Raw) (hk : k x = codeDesignated D q i)
    (hWire : ∀ g, wire (c g) = NativeCodeExtras.genOf P.2.2.1 g)
    (h : NativeCodeExtras.genOf P.2.2.1 (e.symm x) = tag) :
    wire (codeDesignated D q i) = tag := by
  subst c
  calc
    wire (codeDesignated D q i) = wire (k x) := congrArg wire hk.symm
    _ = wire ((e.trans k) (e.symm x)) := congrArg wire (congrArg k (e.apply_symm_apply x).symm)
    _ = tag := (hWire _).trans h

theorem joined_designated (q : Q₀) (i : Fin ((Reg₀).width q))
    (h : NativeCodeExtras.genOf (Packet₀ q).2.2.1
      ((e q).symm ((Model₀ q).designated
        (i.cast (labelCount_registry eq es p root q).symm))) =
      identify ((Packet₀ q).2.1,pairedInputTag i.val)) :
    wire eq es p root e q (codeDesignated Reg₀ q i) =
      identify ((Packet₀ q).2.1,pairedInputTag i.val) :=
  joinedDesignatedGeneric (Packet₀ q) Reg₀ q (e q) (modelGen eq es p root q)
    (chart eq es p root e q) (chart_eq eq es p root e q)
    (wire eq es p root e q)
    ((Model₀ q).designated (i.cast (labelCount_registry eq es p root q).symm)) i
    (identify ((Packet₀ q).2.1,pairedInputTag i.val))
    ((modelProjection eq es p root q).designated i)
    (pairedCodeWireOfCharts_apply eq es p q Mods (chart eq es p root e)) h

def runtimeEvidence (F : ∀ q : Q₀, FourierOccurrences (Packet₀ q))
    (hLaw : ∀ q : Q₀, (Model₀ q).relatorLaw =
      ((F q).completed (Packet₀ q)).map (List.map (fun a => (e q a.1,a.2))))
    (hDest : ∀ (q : Q₀) (i : Fin ((Reg₀).width q)),
      NativeCodeExtras.genOf (Packet₀ q).2.2.1
        ((e q).symm ((Model₀ q).designated (i.cast (labelCount_registry eq es p root q).symm))) =
      identify ((Packet₀ q).2.1,pairedInputTag i.val)) :
    RuntimeEvidence eq es p :=
  runtimeEvidence_of_pairedCertificates eq es p Mods (wire eq es p root e) fun q =>
    pairedRootCodeCertificate_of_occurrences eq es p q Mods (wire eq es p root e)
      (F q) (chart eq es p root e q)
      ((rootChartProjection eq es p root e q).law (F q) (hLaw q))
      (pairedCodeWireOfCharts_apply eq es p q Mods (chart eq es p root e))
      (fun i => joined_designated eq es p root e q i (hDest q i))

end
end HaltingLCS.NativeActualPairedChartJoin

#print axioms HaltingLCS.NativeActualPairedChartJoin.runtimeEvidence
#print axioms HaltingLCS.NativeActualPairedChartJoin.joined_law
#print axioms HaltingLCS.NativeActualPairedChartJoin.joined_designated
