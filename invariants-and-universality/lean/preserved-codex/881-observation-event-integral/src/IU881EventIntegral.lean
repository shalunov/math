import IU881TestedCylinders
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
variable {W P Q : Real M → M.obj}

/-- One law, one observation and the old kernel. Both test arguments
range over the full internal Borel domain. -/
def testedEventIntegral :=
  eventKernel d ∧
  ∀ E, M.mem E (ActualBorel M) →
    FiniteCutLaw M (testedLaw d E) ∧
    FiniteCutLaw M (rawTestLaw d E) ∧
    read M (testedLaw d E) (IU882.C M) = read M (observedMass d) E ∧
    testedLaw d E = rawTestLaw d E ∧
    ∀ X, M.mem X (ActualBorel M) →
      read M (testedLaw d E) X =
        railIntegral (fun y => read M (read M (kernelGraph d) y.v) X) (observedMass d) E ∧
      codedLayers (kernelSection d X) (observedMass d) E ∧
      tendsToCut M (railSum (kernelSection d X) (observedMass d) E)
        (read M d.μ (TapeMeet M X (obsPull M d.G d.B E))) ∧
      railIntegral (fun y => read M (read M (kernelGraph d) y.v) X) (observedMass d) E =
        read M d.μ (TapeMeet M X (obsPull M d.G d.B E)) ∧
      ∀ a : N M,
        railIntegral (fun y => read M (read M (kernelGraph d) y.v) (marked M a X)) (observedMass d) E =
          read M d.μ (marked M a (TapeMeet M X (obsPull M d.G d.B E)))

theorem tested_assembly (k : eventKernel d) (r : ∀ a, borelReadback (atWord d a)) :
    testedEventIntegral d := by
  refine ⟨k,fun E u => ⟨tested_law d k u,raw_test_law d u,(tested_total d k r u).2,
    tested_graph_eq d k r u,fun X x => ?_⟩⟩
  have v := section_unit d k x
  have l := observed_finite d
  have h := tested_identity d k r u x
  refine ⟨tested_read d E x,coded_layers v.r v.b l u,?_,h,tested_marked d k r u x⟩
  rw [← h]
  exact rail_limit v l u

/-- Identify the old kernel and old cylinder readback at the original
unique fair graph, with no extra measure or convergence hypotheses. -/
theorem observation_event_integral (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ m : NativeFair M μ, testedEventIntegral (M:=M) ⟨G,B,μ,p,m,e⟩ := by
  obtain ⟨μ,⟨m,k⟩,_⟩ := observation_event_kernel ad e
  obtain ⟨ν,⟨v,r⟩,_⟩ := observation_borel_integral_readback ad e
  have eq := native_fair_unique v m
  subst ν
  let D : HistoryData M := ⟨G,B,μ,p,m,e⟩
  exact ⟨μ,⟨m,tested_assembly D k r⟩,fun _ h => native_fair_unique h.choose m⟩

/-- Direct form at any supplied fair graph on these same data. -/
theorem observation_tested_event (ad : AD M) (u : M.mem E (ActualBorel M))
    (x : M.mem X (ActualBorel M)) :
    railIntegral (fun y => read M (read M (kernelGraph d) y.v) X) (observedMass d) E =
      read M d.μ (TapeMeet M X (obsPull M d.G d.B E)) ∧
    ∀ a : N M,
      railIntegral (fun y => read M (read M (kernelGraph d) y.v) (marked M a X)) (observedMass d) E =
        read M d.μ (marked M a (TapeMeet M X (obsPull M d.G d.B E))) := by
  obtain ⟨μ,⟨m,k⟩,_⟩ := observation_event_integral ad d.e
  have eq := native_fair_unique m d.m
  subst μ
  exact ((k.2 E u).2.2.2.2 X x).2.2.2

end IU881.Freeze
