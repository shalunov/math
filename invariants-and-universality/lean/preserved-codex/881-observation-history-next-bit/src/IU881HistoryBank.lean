import IU881LawfulNames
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

def zeroNames (a : N M) := tapeSet M (fun y => historyQ d a y = M.empty)

theorem zero_test (a : N M) : BTest M (fun y => historyQ d a y = M.empty) :=
  (history_rails d a).eq (fixedRails (numerical_zero M))

theorem zero_names (a : N M) (y : Real M) : M.mem y.v (zeroNames d a) ↔ historyQ d a y = M.empty :=
  tapeSet_real (zero_test d a).code y

theorem zero_marked (a : N M) (r : borelReadback (atWord d a)) :
    read M d.μ (marked M a (obsPull M d.G d.B (zeroNames d a))) = M.empty := by
  have b : M.mem (zeroNames d a) (ActualBorel M) := (zero_test d a).borel
  have z := pull_borel d.e b
  have k : lowerIntegral (atWord d a) (obsPull M d.G d.B (zeroNames d a)) =
      read M d.μ (marked M a (obsPull M d.G d.B (zeroNames d a))) := (r.2.2.2.2 _ b).2
  have h := integral_upper (atWord d a) z (numerical_zero M) (fun t u => by
    have hz := (zero_names d a _).mp ((pull_mem _ _ _ _).mp u).2
    change M.sub (historyQ d a (observes d (view M t))) M.empty
    rw [observes,hz]
    exact subId _)
  rw [k,show (atWord d a).μ = d.μ from rfl,cutMul_comm (numerical_zero M) (d.m.1.1.2 _ z),cut_mul_zero (d.m.1.1.2 _ z)] at h
  exact eqSub h (subNil _)

def missedHistory (a : N M) (x : Real M) :=
  M.mem x.v (inputCell M a) ∧ historyQ d a (observes d x) = M.empty

theorem missed_code : tapeSequence M (missedHistory d) := fun i v =>
  (v.v.mem (inputCellV i)).and ((historyV d i (observationV _ _ v)).eq (V.const _))

theorem missed_eq (a : N M) :
    tapeSet M (missedHistory d a) = marked M a (obsPull M d.G d.B (zeroNames d a)) := by
  apply event_congr (fun v => missed_code d (Num.const _) v)
    (marked_borel a (pull_borel d.e (zero_test d a).borel))
  intro x
  have c : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  rw [marked,tapeMeet_spec,pull_mem,view_eq,and_iff_right c,tapeSet_real (zero_test d a).code]
  rfl

theorem missed_zero (a : N M) (r : borelReadback (atWord d a)) :
    zeroEvent M d.μ (missedHistory d a) := by
  unfold zeroEvent
  rw [missed_eq]
  exact ⟨marked_borel a (pull_borel d.e (zero_test d a).borel),zero_marked d a r⟩

def historyBank := tapeRoster M (missedHistory d)

theorem bank_null (r : ∀ a, borelReadback (atWord d a)) :
    Maps M M.omega (ActualBorel M) (historyBank d) ∧
    (∀ i : N M, read M (historyBank d) i.v = marked M i (obsPull M d.G d.B (zeroNames d i))) ∧
    M.mem (RosterUnion M (historyBank d)) (ActualBorel M) ∧
    read M d.μ (RosterUnion M (historyBank d)) = M.empty := by
  obtain ⟨t,v,u⟩ := tape_roster (missed_code d) (fun i => (missed_zero d i (r i)).1)
  have h := null_ex d.m (missed_code d) (fun i => missed_zero d i (r i))
  unfold zeroEvent at h
  rw [u] at h
  exact ⟨t,fun i => (v i).trans (missed_eq d i),h⟩

def goodInputs :=
  TapeMeet M (obsPull M d.G d.B (lawfulSet d))
    (ClopenDiff M (IU882.C M) (RosterUnion M (historyBank d)))

theorem good_full (r : ∀ a, borelReadback (atWord d a)) :
    M.mem (goodInputs d) (ActualBorel M) ∧ read M d.μ (goodInputs d) = CutOne M := by
  obtain ⟨_,_,b,h⟩ := bank_null d r
  have u := (actualBorel_sigma M).2.2.1 _ b
  have g := probability_complement_sum d.m.1 b
  rw [h,cutAdd_comm (numerical_zero M) (d.m.1.1.2 _ u),cut_add_zero (d.m.1.1.2 _ u)] at g
  have k : M.mem (obsPull M d.G d.B (lawfulSet d)) (ActualBorel M) := pull_borel d.e (lawful_test d).borel
  exact ⟨borel_meet k u,(conull_meet d.m k u g).symm.trans (lawful_pull_full d)⟩

theorem good_history (r : ∀ a, borelReadback (atWord d a)) (v : M.mem x.v (goodInputs d)) :
    M.mem (observes d x).v (lawfulSet d) ∧
    ∀ i, M.mem x.v (inputCell M i) → historyQ d i (observes d x) ≠ M.empty := by
  obtain ⟨l,h⟩ := (tapeMeet_spec _ _ _).mp v
  rw [pull_mem,view_eq] at l
  refine ⟨l.2,fun i s t => ?_⟩
  apply ((clopenDiff_spec _ _ _).mp h).2
  apply (rosterUnion_spec _ _).mpr
  refine ⟨l.1,i,?_⟩
  rw [(bank_null d r).2.1,← missed_eq]
  exact (tapeSet_real (P:=missedHistory d i) (fun w => missed_code d (Num.const _) w) x).mpr ⟨s,t⟩

end IU881.Freeze
