import IU881BlockIntegrated
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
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
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

theorem charged_unit (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M) (m : Nat)
    (i : N M) : UnitRail M (charged d X j l m i) := along_energy d ad e j m _

theorem squared_unit (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M) (m : Nat)
    (i : N M) : UnitRail M (squared d X j l m i) := along_second d ad e j _

def expectation (d : HistoryData M) (J : N M → Real M → M.obj) (k : N M) :=
  railIntegral (J k) d.μ (IU882.C M)

theorem expectation_table {J : N M → Real M → M.obj} (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) :
    wordTable M (NumberCuts M) (expectation d J) :=
  mean_table c p (fair_law d.m) (actualBorel_sigma _).2.1

theorem expected_step (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M) (m : Nat) (i : N M) :
    CutAdd M (expectation d (charged d X j l m) i) (expectation d (squared d X j l m) i) =
      expectation d (squared d X j l m) (S i) := by
  have v := step_on_names d ad e j (start l m i) m (actualBorel_sigma M).2.1
  rw [pull_top,← start_step] at v
  exact v

theorem telescope_tables {s t : N M → M.obj} (a : wordTable M (NumberCuts M) s)
    (b : wordTable M (NumberCuts M) t) (h : ∀ i, CutAdd M (s i) (t i) = t (S i)) (k : N M) :
    CutAdd M (SumTo M (wordGraph M s) k) (t 0) = t k := by
  have r := accSum a.1 a.2
  have w := accSum b.1 b.2
  apply D.ind (r:=fun i => CutAdd M (SumTo M (wordGraph M s) i) (t 0) = t i) _ _ _ k
  · exact (vCutOp false r.code (V.const _)).eq (term_graph b)
  · rw [r.start,cutAdd_comm (numerical_zero M) (w.term 0),cut_add_zero (w.term 0)]
  intro i ih
  rw [r.step,cutAdd_comm (r.value i) (r.term i),cut_add_assoc (r.term i) (r.value i) (w.term 0),ih,h]

theorem finite_energy (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M) (m : Nat) (k : N M) :
    CutAdd M (SumTo M (meanRow (charged d X j l m) d.μ (IU882.C M)) k)
      (expectation d (squared d X j l m) 0) = expectation d (squared d X j l m) k :=
  telescope_tables (expectation_table d (charged_code d X j l m) (charged_unit d ad e j l m))
    (expectation_table d (squared_code d X j l m) (squared_unit d ad e j l m))
    (expected_step d ad e j l m) k

theorem mean_bound (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M) (m : Nat) :
    M.sub (CountableCutSum M (meanRow (charged d X j l m) d.μ (IU882.C M))) (CutOne M) := by
  have v := expectation_table d (charged_code d X j l m) (charged_unit d ad e j l m)
  have w := expectation_table d (squared_code d X j l m) (squared_unit d ad e j l m)
  have u := (actualBorel_sigma M).2.1
  intro t h
  obtain ⟨i,r⟩ := (countableCutSum_has _ _).mp h
  have s := cut_add_increasing (sumTo_mem v.1 i) ((accSum w.1 w.2).term 0)
  change M.sub _ (CutAdd M (SumTo M (meanRow (charged d X j l m) d.μ (IU882.C M)) i)
    (expectation d (squared d X j l m) 0)) at s
  rw [finite_energy d ad e] at s
  exact (fair_law d.m).2.2.1 _ u _ (rail_dom (squared_unit d ad e j l m i) (fair_law d.m) u _ (s _ r))

theorem energy_null (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M) (m : Nat) :
    zeroEvent M d.μ (overEvery (charged d X j l m)) := by
  have c : RailBank M (charged d X j l m) := charged_code d X j l m
  have p := charged_unit d ad e j l m
  have g := (over_test c p).borel
  have r := over_null c p d.m.1 (actualBorel_sigma M).2.1 (mean_bound d ad e j l m)
  rw [meet_sym,meet_top g] at r
  exact ⟨g,r⟩

theorem energy_finite (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M) (m : Nat)
    (x : Real M) (h : ¬ overEvery (charged d X j l m) x) :
    CutSummable M (fun i => charged d X j l m i x) :=
  (row_bounded (path_row (charged_code d X j l m) (charged_unit d ad e j l m) x)).mp h

end IU881.Freeze.Block
