import IU881KernelTests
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

/-- One full set works simultaneously for every internal cylinder.
All names, including those outside the set, receive probability graphs. -/
def eventKernel :=
  BorelProbability M (observedMass d) ∧
  (∀ E, M.mem E (ActualBorel M) → read M (observedMass d) E = read M d.μ (obsPull M d.G d.B E)) ∧
  M.mem (kernelNames d) (ActualBorel M) ∧
  read M (observedMass d) (kernelNames d) = CutOne M ∧
  read M d.μ (obsPull M d.G d.B (kernelNames d)) = CutOne M ∧
  Maps M (IU882.C M) (MapSpace M (ActualBorel M) (NumberCuts M)) (kernelGraph d) ∧
  (∀ z, M.mem z (IU882.C M) → BorelProbability M (read M (kernelGraph d) z)) ∧
  (∀ z : Real M, read M (kernelGraph d) z.v = eventLaw d z ∧
    (¬ M.mem z.v (kernelNames d) → read M (kernelGraph d) z.v = d.μ) ∧
    (M.mem z.v (kernelNames d) →
      M.mem z.v (lawfulSet d) ∧ historyQ d (emptyWord M) z = CutOne M ∧
      ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) (nameWeights d z) ∧
      read M (kernelGraph d) z.v = ActualMeasure M (nameClopen d z) ∧
      (∀ (n : N M) (x : Real M),
        read M (nameWeights d z) (M.ordered n.v x.v) = historyQ d (Cyl x n) z ∧
        read M (read M (kernelGraph d) z.v) (TapeCylinder M n x) = historyQ d (Cyl x n) z) ∧
      ∀ n w, Level n w → read M (read M (kernelGraph d) z.v) (inputCell M w) = historyQ d w z)) ∧
  (∀ E, M.mem E (ActualBorel M) → CutRails M (fun z => read M (read M (kernelGraph d) z.v) E)) ∧
  Maps M (ActualBorel M) (MapSpace M M.omega (ActualBorel M)) (kernelTable d) ∧
  ∀ E, M.mem E (ActualBorel M) → ∀ q : QPos M,
    read M (read M (kernelTable d) E) (qCode q) = kernelTest d E q ∧
    ∀ z : Real M, M.mem z.v (read M (read M (kernelTable d) E) (qCode q)) ↔
      cutHas (read M (read M (kernelGraph d) z.v) E) q

theorem kernel_assembly (ad : AD M) (s : historySets d)
    (r : borelReadback (atWord d (emptyWord M))) : eventKernel d := by
  obtain ⟨v,u⟩ := names_full d s r
  obtain ⟨a,b⟩ := kernel_table d ad s
  refine ⟨s.1,s.2.1,names_borel d,v,u,kernel_maps d ad s,?_,?_,
    fun _ => kernel_event_rails d ad s,a,
    fun E h q => ⟨b E h q,kernel_test_mem d ad s h q⟩⟩
  · intro z h
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp h
    rw [kernel_read]
    exact event_probability d ad s x
  intro z
  rw [kernel_read]
  refine ⟨rfl,fun h => ite_eq_right h,fun h => ?_⟩
  obtain ⟨k,t⟩ := (names_mem d z).mp h
  refine ⟨k,t,weights_projective d s h,ite_eq_left h,
    fun n x => ⟨weights_read d z n x,event_cylinder d s h n x⟩,?_⟩
  rintro n w ⟨x,rfl⟩
  rw [inputCell_eq,event_cylinder d s h]

/-- The native one-observation event kernel. The two checked inputs are
identified by uniqueness of the entire original NativeFair graph. -/
theorem observation_event_kernel (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ m : NativeFair M μ, eventKernel (M:=M) ⟨G,B,μ,p,m,e⟩ := by
  obtain ⟨μ,⟨m,t⟩,_⟩ := observation_history_next_bit ad e
  obtain ⟨ν,⟨v,r⟩,_⟩ := observation_borel_integral_readback ad e
  have eq := native_fair_unique v m
  subst ν
  let D : HistoryData M := ⟨G,B,μ,p,m,e⟩
  exact ⟨μ,⟨m,kernel_assembly D ad t.2.1 (r (emptyWord M))⟩,fun _ h => native_fair_unique h.choose m⟩

end IU881.Freeze
