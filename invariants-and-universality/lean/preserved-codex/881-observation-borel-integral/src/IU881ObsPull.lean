import IU881ObservationReadback
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}

def obsPull (M : Model.{u}) (G B E : M.obj) :=
  tapeSet M (fun x => M.mem (observation M G B x).v E)

theorem obsPullV (G B : M.obj) (v : V A f) :
    V A (fun t => obsPull M G B (f t)) :=
  vcut (V.const _) ((observationV G B (RV.view (V.last A))).v.mem v.up)

theorem pull_mem (G B E t : M.obj) :
    M.mem t (obsPull M G B E) ↔
      M.mem t (IU882.C M) ∧ M.mem (observation M G B (view M t)).v E :=
  tapeSet_mem (P:=fun x => M.mem (observation M G B x).v E)
    (fun v => (observationV G B v).v.mem (V.const E)) _

theorem pull_cylinder (G B : M.obj) (n : N M) (r : Real M) :
    obsPull M G B (TapeCylinder M n r) = observationCell M G B (Cyl r n) := by
  apply M.ext
  intro t
  have c : M.mem (observation M G B (view M t)).v (IU882.C M) :=
    (M.power_spec _ _).mpr (Real.sub _)
  rw [pull_mem,tapeCylinder_spec,view_eq,and_iff_right c,observationCell_mem]
  exact and_congr_right fun _ => ⟨fun d => (own r n).transfer (by rwa [Cyl,lo_tab]),agreeCyl⟩

theorem pull_top (G B : M.obj) : obsPull M G B (IU882.C M) = IU882.C M :=
  M.ext _ _ fun t => (pull_mem _ _ _ t).trans
    ⟨And.left,fun h => ⟨h,(M.power_spec _ _).mpr (Real.sub _)⟩⟩

theorem pull_zero (G B : M.obj) : obsPull M G B M.empty = M.empty :=
  M.ext _ _ fun t => (pull_mem _ _ _ t).trans
    (iff_of_false (fun h => M.empty_spec _ h.2) (M.empty_spec t))

theorem pull_diff (G B X Y : M.obj) :
    obsPull M G B (ClopenDiff M X Y) = ClopenDiff M (obsPull M G B X) (obsPull M G B Y) := by
  apply M.ext
  intro t
  simp only [pull_mem,clopenDiff_spec]
  exact ⟨fun ⟨u,h,s⟩ => ⟨⟨u,h⟩,fun j => s j.2⟩,fun ⟨⟨u,h⟩,s⟩ => ⟨u,h,fun j => s ⟨u,j⟩⟩⟩

def pulled (M : Model.{u}) (G B F : M.obj) :=
  graphOn M M.omega (fun t => obsPull M G B (read M F t))

theorem pulled_read (G B F : M.obj) (n : N M) :
    read M (pulled M G B F) n.v = obsPull M G B (read M F n.v) :=
  rd_graph (obsPullV G B ((V.const F).rd (V.root M))) n.ok

theorem pull_union (G B F : M.obj) :
    obsPull M G B (RosterUnion M F) = RosterUnion M (pulled M G B F) := by
  apply M.ext
  intro t
  have c : M.mem (observation M G B (view M t)).v (IU882.C M) :=
    (M.power_spec _ _).mpr (Real.sub _)
  rw [pull_mem,rosterUnion_spec,rosterUnion_spec,and_iff_right c]
  apply and_congr_right
  intro h
  exact exists_congr fun j => by rw [pulled_read,pull_mem,and_iff_right h]

theorem pull_disjoint (G B : M.obj) (d : DisjointRoster M F) :
    DisjointRoster M (pulled M G B F) := by
  intro i j l t
  rw [pulled_read,pulled_read,pull_mem,pull_mem]
  exact fun h => d i j l _ ⟨h.1.2,h.2.2⟩

def pullClass (M : Model.{u}) (G B : M.obj) :=
  cut M (ActualBorel M) (fun t => M.mem (obsPull M G B t) (ActualBorel M))

theorem pullClass_spec (G B E : M.obj) :
    M.mem E (pullClass M G B) ↔
      M.mem E (ActualBorel M) ∧ M.mem (obsPull M G B E) (ActualBorel M) :=
  mem_cut _ ((obsPullV G B (V.root M)).mem (V.const _)) _

theorem pull_class_sigma (e : obstructs p G B) : OpenSigma M (pullClass M G B) := by
  have s := actualBorel_sigma M
  have a := pullClass_spec G B
  apply openSigma_of_cylinders
  · refine ⟨fun _ h => s.1 _ ((a _).mp h).1,(a _).mpr ⟨s.2.1,by rw [pull_top]; exact s.2.1⟩,?_,?_⟩
    · intro X h
      obtain ⟨x,y⟩ := (a _).mp h
      exact (a _).mpr ⟨s.2.2.1 _ x,by rw [pull_diff,pull_top]; exact s.2.2.1 _ y⟩
    intro F h
    have d : Maps M M.omega (ActualBorel M) F :=
      ⟨h.1,fun i hi => ((a _).mp (h.2 i hi)).1⟩
    have k : Maps M M.omega (ActualBorel M) (pulled M G B F) :=
      maps_graph (obsPullV G B ((V.const F).rd (V.root M))) (fun i hi => ((a _).mp (h.2 i hi)).2)
    exact (a _).mpr ⟨s.2.2.2 _ d,by rw [pull_union]; exact s.2.2.2 _ k⟩
  intro n r
  exact (a _).mpr ⟨native_borel_cylinder n r,by rw [pull_cylinder]; exact observationCell_borel e _⟩

theorem pull_borel (e : obstructs p G B) (h : M.mem E (ActualBorel M)) :
    M.mem (obsPull M G B E) (ActualBorel M) :=
  ((pullClass_spec _ _ _).mp (((actualBorel_spec _).mp h).2 _ (pull_class_sigma e))).2

end IU881.Freeze
