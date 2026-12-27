import IU881RatioRails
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

def lawfulName (y : Real M) := ∀ a : N M, Level (lo a) a → forkAt d a y
def lawfulSet := tapeSet M (lawfulName d)

theorem forkAtD (v : Num A i) (u : RV A y) : D A (fun t => forkAt d (i t) (y t)) :=
  (historyV d v u).eq (vCutOp false (historyV d (appendD v (Num.const _)) u)
    (historyV d (appendD v (Num.const _)) u))

theorem lawful_test : BTest M (lawfulName d) := by
  apply test_all (J:=fun i x => Level (lo i) i → forkAt d i x)
    (fun i u => (levelD i.lo i).imp (forkAtD d i u))
  intro i
  exact (test_const M _).implies ((history_rails d i).eq
    ((history_rails d (extend i 0)).add (history_rails d (extend i 1))))

theorem lawful_mem (y : Real M) : M.mem y.v (lawfulSet d) ↔ lawfulName d y :=
  tapeSet_real (lawful_test d).code y

theorem lawful_split {y : Real M} (v : M.mem y.v (lawfulSet d)) (h : Level n a) :
    forkAt d a y := by
  apply (lawful_mem d y).mp v a
  obtain ⟨z,rfl⟩ := h
  rw [Cyl,lo_tab]
  exact ⟨z,rfl⟩

theorem child_pair {y : Real M} (v : M.mem y.v (lawfulSet d)) (h : Level n a)
    (z : b = 0 ∨ b = 1) :
    unitPair M (historyQ d a y) (historyQ d (extend a b) y) := by
  have r := lawful_split d v h
  unfold forkAt at r
  refine ⟨history_cut d _ _,history_cut d _ _,subNil _,?_,history_bound d _ _⟩
  rw [r]
  rcases z with rfl|rfl
  · exact cut_add_increasing (history_cut d _ _) (history_cut d _ _)
  rw [cutAdd_comm (history_cut d _ _) (history_cut d _ _)]
  exact cut_add_increasing (history_cut d _ _) (history_cut d _ _)

def observedMass := graphOn M (ActualBorel M) (fun E => read M d.μ (obsPull M d.G d.B E))

theorem observed_read (u : M.mem E (ActualBorel M)) :
    read M (observedMass d) E = read M d.μ (obsPull M d.G d.B E) :=
  rd_graph ((V.const d.μ).rd (obsPullV _ _ (V.root M))) u

theorem observed_law : BorelProbability M (observedMass d) := by
  have z : FiniteCutLaw M (observedMass d) := pull_graph_law d.e (fair_law d.m)
    (maps_graph ((V.const d.μ).rd (obsPullV d.G d.B (V.root M)))
      (fun _ h => d.m.1.1.2 _ (pull_borel d.e h))) (fun _ => observed_read d)
  refine ⟨z.1,z.2.1,?_,z.2.2.2⟩
  rw [observed_read d (actualBorel_sigma M).2.1,pull_top,d.m.1.2.2.1]

theorem lawful_pull_full : read M d.μ (obsPull M d.G d.B (lawfulSet d)) = CutOne M := by
  have b := pull_borel d.e (lawful_test d).borel
  obtain ⟨S,s,u,h⟩ := observation_limit d.m d.e
  apply eqSub (probability_cut_bounded d.m.1 b)
  rw [← u]
  apply probability_mono d.m.1 s b
  intro t ht
  obtain ⟨y,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp s).1 _ ht)
  rw [pull_mem,view_eq,tapeSet_real (lawful_test d).code]
  exact ⟨(M.power_spec _ _).mpr y.sub,fun a v => history_limit d (x:=y) v (h y ht)⟩

theorem lawful_full : read M (observedMass d) (lawfulSet d) = CutOne M :=
  (observed_read d (lawful_test d).borel).trans (lawful_pull_full d)

end IU881.Freeze
