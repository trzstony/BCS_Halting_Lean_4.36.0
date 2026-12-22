import NativeStableRootCode

/-! Changing the names of finite coordinate and label indices preserves
the physical generators, designated names, and completed relator law. -/
set_option autoImplicit false
namespace HaltingLCS.NativeStableRootCode

open Papers.LowTotalDegree.BCSHalting.CVYBase

noncomputable section

variable {n n' l l' : ℕ}
variable {v : Fin l → Binary n} {v' : Fin l' → Binary n'}
variable {μ : PMF (Fin l)} {μ' : PMF (Fin l')}

def transport (C : Model v μ) (hn : n = n') (hl : l = l')
    (hv : ∀ i j, v' i j = v (i.cast hl.symm) (j.cast hn.symm))
    (hm : ∀ i, μ' i = μ (i.cast hl.symm)) : Model v' μ' := by
  subst n'
  subst l'
  have ev : v' = v := funext fun i => funext fun j => hv i j
  have em : μ' = μ := DFunLike.ext _ _ hm
  subst v'
  subst μ'
  exact C

def transportGen (C : Model v μ) (hn : n = n') (hl : l = l')
    (hv : ∀ i j, v' i j = v (i.cast hl.symm) (j.cast hn.symm))
    (hm : ∀ i, μ' i = μ (i.cast hl.symm)) :
    C.Gen ≃ (transport C hn hl hv hm).Gen := by
  subst n'
  subst l'
  have ev : v' = v := funext fun i => funext fun j => hv i j
  have em : μ' = μ := DFunLike.ext _ _ hm
  subst v'
  subst μ'
  simpa [transport] using Equiv.refl C.Gen

theorem transportGen_designated (C : Model v μ) (hn : n = n') (hl : l = l')
    (hv : ∀ i j, v' i j = v (i.cast hl.symm) (j.cast hn.symm))
    (hm : ∀ i, μ' i = μ (i.cast hl.symm)) (i : Fin l') :
    transportGen C hn hl hv hm (C.designated (i.cast hl.symm)) =
      (transport C hn hl hv hm).designated i := by
  subst n'
  subst l'
  have ev : v' = v := funext fun i => funext fun j => hv i j
  have em : μ' = μ := DFunLike.ext _ _ hm
  subst v'
  subst μ'
  rfl

theorem transportGen_law (C : Model v μ) (hn : n = n') (hl : l = l')
    (hv : ∀ i j, v' i j = v (i.cast hl.symm) (j.cast hn.symm))
    (hm : ∀ i, μ' i = μ (i.cast hl.symm)) :
    (transport C hn hl hv hm).relatorLaw = C.relatorLaw.map
      (List.map (fun a => (transportGen C hn hl hv hm a.1,a.2))) := by
  subst n'
  subst l'
  have ev : v' = v := funext fun i => funext fun j => hv i j
  have em : μ' = μ := DFunLike.ext _ _ hm
  subst v'
  subst μ'
  change C.relatorLaw = C.relatorLaw.map (List.map (fun a : C.Gen × Bool => (a.1,a.2)))
  rw [show (fun a : C.Gen × Bool => (a.1,a.2)) = id from funext fun a => Prod.eta a]
  rw [List.map_id_fun, PMF.map_id]


structure Installation (C : Model v μ) (v' : Fin l' → Binary n') (μ' : PMF (Fin l'))
    (hl : l = l') where
  model : Model v' μ'
  toGen : C.Gen ≃ model.Gen
  designated : ∀ i, toGen (C.designated (i.cast hl.symm)) = model.designated i
  law : model.relatorLaw = C.relatorLaw.map (List.map fun a => (toGen a.1,a.2))

def installation (C : Model v μ) (hn : n = n') (hl : l = l')
    (hv : ∀ i j, v' i j = v (i.cast hl.symm) (j.cast hn.symm))
    (hm : ∀ i, μ' i = μ (i.cast hl.symm)) : Installation C v' μ' hl :=
  ⟨transport C hn hl hv hm, transportGen C hn hl hv hm,
    transportGen_designated C hn hl hv hm, transportGen_law C hn hl hv hm⟩

end
end HaltingLCS.NativeStableRootCode

#print axioms HaltingLCS.NativeStableRootCode.transportGen_designated
#print axioms HaltingLCS.NativeStableRootCode.transportGen_law
