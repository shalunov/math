import IU881HistoryStops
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
open IU222FO.CertifiedRecoding

theorem roster_scale_le (l : FiniteCutLaw M μ) (m : FiniteCutLaw M ν)
    (r : M.mem R (NumberCuts M)) (f : Maps M M.omega (ActualBorel M) F) (v : DisjointRoster M F)
    (h : ∀ i : N M, M.sub (read M μ (read M F i.v)) (CutMul M R (read M ν (read M F i.v)))) :
    M.sub (read M μ (RosterUnion M F)) (CutMul M R (read M ν (RosterUnion M F))) := by
  have a := law_values l.1 f
  have c := law_values m.1 f
  have p := accSum (t:=fun i => read M μ (read M F i.v)) a (fun _ => values_read _ _ _)
  have s := accSum (t:=fun i => read M ν (read M F i.v)) c (fun _ => values_read _ _ _)
  rw [l.2.2.2 _ f v,m.2.2.2 _ f v]
  intro t u
  obtain ⟨i,g⟩ := (countableCutSum_has _ _).mp u
  exact cut_left_scale_mono r (s.value i) (countableCutSum_mem c)
    (fun _ y => (countableCutSum_has _ _).mpr ⟨i,y⟩) _ (accLe p (accScale s r) h i _ g)

def lowInside (n j : N M) (U : M.obj) (q : QPos M) (a : N M) (z : Real M) :=
  M.sub (inputCell M a) U ∧ ¬ cutHas (flipPosterior d n a j z) q

theorem low_code (n j : N M) (U : M.obj) (q : QPos M) : tapeSequence M (lowInside d n j U q) :=
  fun i v => (dsub (inputCellV i) (V.const U)).and
    ((V.const _).mem (flipPosteriorV d n i (Num.const j) v)).neg

theorem low_test (ad : AD M) (n j : N M) (U : M.obj) (q : QPos M) (i : N M) :
    BTest M (lowInside d n j U q i) :=
  (test_const M _).conj ((posterior_unit d ad n i j).r.has q).neg

theorem stop_low_bound (ad : AD M) (n j : N M) (U : M.obj) (q : QPos M) (a : N M) :
    M.sub (read M d.μ (TapeMeet M (indexClass d n j) (nameStop d (lowInside d n j U q) a)))
      (CutMul M (RationalCut M q) (read M d.μ (nameStop d (lowInside d n j U q) a))) := by
  let J := lowInside d n j U q
  have g := firstName_test (low_code d n j U q) (low_test d ad n j U q) a
  let V := tapeSet M (firstName J a)
  have e : M.mem V (ActualBorel M) := g.borel
  have c := (posterior_unit d ad n a j).tape d
  have t := history_borel d a e
  have eq : TapeMeet M (indexClass d n j) (nameStop d J a) =
      markedTest d (marked M a (indexClass d n j)) V := by
    rw [nameStop,historyEvent,markedTest,marked,marked,meet_sym (inputCell M a) (indexClass d n j),
      meet_assoc]
  rw [eq,← flip_unweighted d ad n a j e]
  apply (rail_between c (fair_law d.m) t (numerical_zero M) (rationalCut_mem q) _).2
  intro x h
  have y := (tapeSet_real g.code (observes d x)).mp ((history_mem _ _ _ _).mp h).2
  exact ⟨subNil _,rational_not_mem (c.r.cut x) y.2.1.2⟩

theorem hit_low_bound (ad : AD M) (n j : N M) (U : M.obj) (q : QPos M) :
    M.sub (read M d.μ (TapeMeet M (indexClass d n j) (nameHit d (lowInside d n j U q))))
      (CutMul M (RationalCut M q) (read M d.μ (nameHit d (lowInside d n j U q)))) := by
  have c : tapeSequence M (lowInside d n j U q) := low_code d n j U q
  have g := low_test d ad n j U q
  have w := nameStop_table d c g
  have t := fair_law d.m
  rw [← restricted_read d.μ (indexClass d n j) (nameHit_borel d c g)]
  apply roster_scale_le (restricted_law t (index_borel d n j)) t (rationalCut_mem q) w.1
    (nameStop_disjoint d c g)
  intro i
  rw [restricted_read _ _ (w.1.2 _ i.ok),w.2]
  exact stop_low_bound d ad n j U q i

theorem hit_low_sub (ad : AD M) (n j : N M) (U : M.obj) (q : QPos M) :
    M.sub (nameHit d (lowInside d n j U q)) U := by
  have c : tapeSequence M (lowInside d n j U q) := low_code d n j U q
  have g := low_test d ad n j U q
  intro t u
  obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (nameHit_borel d c g)).1 _ u)
  obtain ⟨i,l⟩ := (nameHit_mem d c g x).mp u
  exact l.1 _ ((inputCell_spec _ _).mpr ⟨(M.power_spec _ _).mpr x.sub,by rw [view_eq]; exact own x i⟩)

end IU881.Freeze
