import IU881RootTest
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

def rootedNames := tapeSet M (fun y => historyQ d (emptyWord M) y = CutOne M)

theorem rooted_test : BTest M (fun y => historyQ d (emptyWord M) y = CutOne M) :=
  (history_rails d _).eq (fixedRails (cutOne_mem M))

theorem root_iff (y : Real M) : historyQ d (emptyWord M) y = CutOne M ↔
    ¬ ∃ i : N M, rootMiss d (qRead M i.v) y := by
  constructor
  · rintro e ⟨i,u,k⟩
    exact k (e.symm ▸ u)
  intro h
  apply numerical_cut_ext (history_cut d _ _) (cutOne_mem M)
  intro q
  refine ⟨history_bound d _ _ _,fun u => ?_⟩
  apply Classical.byContradiction
  intro v
  apply h
  refine ⟨cp q.num q.den,?_⟩
  change rootMiss d (qRead M (qCode q)) y
  rw [qRead_code]
  exact ⟨u,v⟩

theorem rooted_pull_full (r : borelReadback (atWord d (emptyWord M))) :
    read M d.μ (obsPull M d.G d.B (rootedNames d)) = CutOne M := by
  let P := fun x => ∃ i : N M, rootMiss d (qRead M i.v) (observes d x)
  have s : Region M P := tape_ex (F:=fun i x => rootMiss d (qRead M i.v) (observes d x)) (root_bank_code d)
  have id : obsPull M d.G d.B (rootedNames d) = ClopenDiff M (IU882.C M) (tapeSet M P) := by
    apply M.ext
    intro t
    rw [pull_mem,rootedNames,tapeSet_real (rooted_test d).code,root_iff,clopenDiff_spec,tapeSet_mem s]
    exact and_congr_right fun h => by rw [and_iff_right h]; rfl
  obtain ⟨b,z⟩ := root_bad_union d r
  have u := d.m.1.1.2 _ ((actualBorel_sigma M).2.2.1 _ b)
  have h := probability_complement_sum d.m.1 b
  rw [z,cutAdd_comm (numerical_zero M) u,cut_add_zero u] at h
  rw [id]
  exact h

def kernelNames := TapeMeet M (lawfulSet d) (rootedNames d)

theorem names_borel : M.mem (kernelNames d) (ActualBorel M) :=
  borel_meet (lawful_test d).borel (rooted_test d).borel

theorem names_mem (y : Real M) : M.mem y.v (kernelNames d) ↔
    M.mem y.v (lawfulSet d) ∧ historyQ d (emptyWord M) y = CutOne M := by
  rw [kernelNames,tapeMeet_spec,rootedNames,tapeSet_real (rooted_test d).code]

theorem names_full (s : historySets d) (r : borelReadback (atWord d (emptyWord M))) :
    read M (observedMass d) (kernelNames d) = CutOne M ∧
    read M d.μ (obsPull M d.G d.B (kernelNames d)) = CutOne M := by
  have w : M.mem (rootedNames d) (ActualBorel M) := (rooted_test d).borel
  have p := s.2.2.1
  have v := s.2.2.2.1
  rw [observed_read d p] at v
  rw [observed_read d (names_borel d),kernelNames,pull_meet,
    ← conull_meet d.m (pull_borel d.e p) (pull_borel d.e w) (rooted_pull_full d r)]
  exact ⟨v,v⟩

end IU881.Freeze
