import IU881NameWeights
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}

/-- Transport the two concrete graph constructors by their actual
membership tests, including when the body has a free name parameter. -/
theorem codedGraphV {p : Γ → M.obj → M.obj} (E : M.obj)
    (u : V A.up (fun t => p t.1 t.2)) (c : ∀ t, V (base M) (p t)) :
    V A (fun t => InternalGraph M E (p t)) := by
  have eq : (fun t => InternalGraph M E (p t)) = (fun t => graphOn M E (p t)) :=
    funext fun t => M.ext _ _ fun z =>
      (internal_graph_spec (I:=E) (c t) z).trans (mem_graph E (c t) z).symm
  rw [eq]
  exact vgraph (V.const E) u

def nameClopen (y : Real M) :=
  ClopenLaw M (NumberCuts M) M.empty (CutOperator M false) (nameWeights d y)

theorem nameClopenV (v : RV A y) : V A (fun t => nameClopen d (y t)) :=
  codedGraphV (p:=fun t => ClopenMass M (NumberCuts M) M.empty (CutOperator M false)
    (nameWeights d (y t))) (ClopenSpace M)
    (vClopenMassParam _ _ _ (nameWeightsV d v.up) (V.last _))
    (fun _ => vClopenMass _ _ _ _ (V.root M))

theorem name_content (s : historySets d) {z : Real M} (u : M.mem z.v (kernelNames d)) :
    ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) (nameClopen d z) :=
  projective_clopen_content (numerical_additive M) (weights_projective d s u)

def eventLaw (y : Real M) :=
  if M.mem y.v (kernelNames d) then ActualMeasure M (nameClopen d y) else d.μ

theorem eventLawV (v : RV A y) : V A (fun t => eventLaw d (y t)) :=
  V.ite (v.v.mem (V.const _))
    (codedGraphV (p:=fun t => OuterCandidate M (nameClopen d (y t))) (ActualBorel M)
      (vOuterCandidate (nameClopenV d v.up) (V.last _))
      (fun _ => vOuterCandidate (V.const _) (V.root M))) (V.const _)

theorem event_probability (ad : AD M) (s : historySets d) (y : Real M) :
    BorelProbability M (eventLaw d y) := by
  unfold eventLaw
  split
  · rename_i h
    exact actual_borel_probability ad (name_content d s h)
  exact d.m.1

theorem event_cylinder (s : historySets d) {z : Real M} (u : M.mem z.v (kernelNames d))
    (n : N M) (x : Real M) :
    read M (eventLaw d z) (TapeCylinder M n x) = historyQ d (Cyl x n) z := by
  have c := tapeCylinder_clopen n x
  rw [eventLaw,ite_eq_left u,actual_borel_probability_clopen (name_content d s u) c,
    nameClopen,IU882.at_read (clopenLaw_graph _ _ _ _) ((clopenSpace_spec _).mpr c),
    clopen_mass_cylinder (numerical_additive M) (weights_projective d s u),weights_read]

def kernelGraph := graphOn M (IU882.C M) (fun z => eventLaw d (view M z))

theorem kernel_maps (ad : AD M) (s : historySets d) :
    Maps M (IU882.C M) (MapSpace M (ActualBorel M) (NumberCuts M)) (kernelGraph d) :=
  maps_graph (eventLawV d (RV.view (V.root M))) fun _ _ =>
    (mapSpace_spec _ _ _).mpr (event_probability d ad s _).1

theorem kernel_read (z : Real M) : read M (kernelGraph d) z.v = eventLaw d z := by
  have c : M.mem z.v (IU882.C M) := (M.power_spec _ _).mpr z.sub
  rw [kernelGraph,rd_graph (eventLawV d (RV.view (V.root M))) c,view_eq]

end IU881.Freeze
