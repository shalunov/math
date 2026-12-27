import IU881FiniteLaw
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

theorem fair_law (m : NativeFair M μ) : FiniteCutLaw M μ :=
  ⟨m.1.1,m.1.2.1,fun _ b => probability_cut_bounded m.1 b,m.1.2.2.2⟩

theorem pulled_maps (e : obstructs p G B) (s : Maps M M.omega (ActualBorel M) F) :
    Maps M M.omega (ActualBorel M) (pulled M G B F) :=
  maps_graph (obsPullV G B ((V.const F).rd (V.root M))) (fun i h => pull_borel e (s.2 i h))

theorem pull_graph_law (e : obstructs p G B) (m : FiniteCutLaw M μ)
    (v : Maps M (ActualBorel M) (NumberCuts M) ν)
    (h : ∀ X, M.mem X (ActualBorel M) → read M ν X = read M μ (obsPull M G B X)) :
    FiniteCutLaw M ν := by
  refine ⟨v,?_,fun X b => ?_,fun F s d => ?_⟩
  · rw [h _ (borel_empty _),pull_zero,m.2.1]
  · rw [h X b]
    exact m.2.2.1 _ (pull_borel e b)
  have t := pulled_maps e s
  have k : Values M μ (pulled M G B F) = Values M ν F := by
    apply maps_ext (law_values m.1 t) (law_values v s)
    intro i hi
    let j : N M := ⟨i,hi⟩
    change read M _ j.v = read M _ j.v
    rw [values_read,values_read,pulled_read,h _ (s.2 _ j.ok)]
  rw [h _ ((actualBorel_sigma M).2.2.2 _ s),pull_union,m.2.2.2 _ t (pull_disjoint G B d),k]

def restricted (M : Model.{u}) (μ X : M.obj) :=
  graphOn M (ActualBorel M) (fun t => read M μ (TapeMeet M X t))

theorem restricted_read (μ X : M.obj) (h : M.mem E (ActualBorel M)) :
    read M (restricted M μ X) E = read M μ (TapeMeet M X E) :=
  rd_graph ((V.const μ).rd (vTapeMeet (V.const X) (V.root M))) h

theorem restricted_law (m : FiniteCutLaw M μ) (x : M.mem X (ActualBorel M)) :
    FiniteCutLaw M (restricted M μ X) := by
  have v : Maps M (ActualBorel M) (NumberCuts M) (restricted M μ X) :=
    maps_graph ((V.const μ).rd (vTapeMeet (V.const X) (V.root M)))
      (fun _ h => m.1.2 _ (borel_meet x h))
  refine ⟨v,?_,fun Y b => ?_,fun F s d => ?_⟩
  · rw [restricted_read _ _ (borel_empty _),meet_sym,meet_empty_left,m.2.1]
  · rw [restricted_read _ _ b]
    exact m.2.2.1 _ (borel_meet x b)
  obtain ⟨H,t,j,k,u⟩ := meet_disjoint_union d X
  have l : Maps M M.omega (ActualBorel M) H := by
    refine ⟨t,fun i hi => ?_⟩
    let r : N M := ⟨i,hi⟩
    change M.mem (read M H r.v) _
    rw [k]; exact borel_meet x (s.2 _ hi)
  have z : Values M μ H = Values M (restricted M μ X) F := by
    apply maps_ext (law_values m.1 l) (law_values v s)
    intro i hi
    let r : N M := ⟨i,hi⟩
    change read M _ r.v = read M _ r.v
    rw [values_read,values_read,k,restricted_read _ _ (s.2 _ r.ok)]
  rw [restricted_read _ _ ((actualBorel_sigma M).2.2.2 _ s),← u,m.2.2.2 _ l j,z]

def aMeasure (M : Model.{u}) (G B μ : M.obj) (a : N M) :=
  graphOn M (ActualBorel M) (fun t => read M μ (marked M a (obsPull M G B t)))

theorem aMeasure_read (G B μ : M.obj) (a : N M) (b : M.mem E (ActualBorel M)) :
    read M (aMeasure M G B μ a) E = read M μ (marked M a (obsPull M G B E)) :=
  rd_graph ((V.const μ).rd (vTapeMeet (V.const (inputCell M a)) (obsPullV G B (V.root M)))) b

theorem aMeasure_law (m : NativeFair M μ) (e : obstructs p G B) (a : N M) :
    FiniteCutLaw M (aMeasure M G B μ a) := by
  have x : M.mem (inputCell M a) (ActualBorel M) := native_borel_cylinder _ _
  apply pull_graph_law e (restricted_law (fair_law m) x)
  · exact maps_graph ((V.const μ).rd (vTapeMeet (V.const (inputCell M a)) (obsPullV G B (V.root M))))
      (fun _ h => m.1.1.2 _ (marked_borel a (pull_borel e h)))
  intro X h
  rw [aMeasure_read _ _ _ _ h,restricted_read _ _ (pull_borel e h)]
  rfl
end IU881.Freeze
