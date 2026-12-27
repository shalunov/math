import IU881NextBit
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

/-- A deficiency is witnessed by a positive rational strictly below one. -/
def rootMiss (q : QPos M) (y : Real M) :=
  cutHas (CutOne M) q ∧ ¬ cutHas (historyQ d (emptyWord M) y) q

theorem root_test (q : QPos M) : BTest M (rootMiss d q) :=
  (test_const M _).conj (((history_rails d (emptyWord M)).has q).neg)

theorem root_bank_code :
    tapeSequence M (fun (i : N M) x => rootMiss d (qRead M i.v) (observes d x)) :=
  fun i v => ((qReadV i.v).mem (V.const _)).and
    ((qReadV i.v).mem (historyV d (Num.const _) (observationV d.G d.B v))).neg

theorem root_read (r : borelReadback (atWord d (emptyWord M))) (e : M.mem E (ActualBorel M)) :
    lowerIntegral (atWord d (emptyWord M)) (obsPull M d.G d.B E) = read M d.μ (obsPull M d.G d.B E) := by
  have t : lowerIntegral (atWord d (emptyWord M)) (obsPull M d.G d.B E) =
      read M d.μ (marked M (emptyWord M) (obsPull M d.G d.B E)) := (r.2.2.2.2 _ e).2
  have z : inputCell M (emptyWord M) = IU882.C M := by
    rw [emptyWord,inputCell_eq,tapeCylinder_zero]
  rw [t,marked,z,meet_sym,meet_top (pull_borel d.e e)]

theorem root_miss_null (r : borelReadback (atWord d (emptyWord M))) (q : QPos M) :
    read M d.μ (obsPull M d.G d.B (tapeSet M (rootMiss d q))) = M.empty := by
  let E := tapeSet M (rootMiss d q)
  let X := obsPull M d.G d.B E
  have b : M.mem E (ActualBorel M) := (root_test d q).borel
  have u : M.mem X (ActualBorel M) := pull_borel d.e b
  have w : M.mem (read M d.μ X) (NumberCuts M) := d.m.1.1.2 _ u
  have v (t) (h : M.mem t X) : rootMiss d q (observes d (view M t)) :=
    (tapeSet_real (root_test d q).code _).mp ((pull_mem _ _ _ _).mp h).2
  by_cases p : cutHas (CutOne M) q
  · have z := rationalCut_mem q
    have l : M.sub (read M d.μ X) (CutMul M (RationalCut M q) (read M d.μ X)) :=
      subChain (show M.sub (read M d.μ X) (lowerIntegral (atWord d (emptyWord M)) X) from
        by rw [show lowerIntegral (atWord d (emptyWord M)) X = read M d.μ X from root_read d r b]
           exact subId _)
        (integral_upper (atWord d (emptyWord M)) u z (fun t h =>
          rational_not_mem (history_cut d _ _) (v t h).2))
    rw [cutMul_comm z w] at l
    apply Classical.byContradiction
    intro ne
    have k := mass_cancel w ne (probability_cut_bounded d.m.1 u) (cutOne_mem M) z
      (rational_cut_below_positive (cutOne_mem M) p) (by rw [cut_mul_one w]; exact l)
    exact qLt_irrefl q ((rationalCut_has _ _).mp (k _ p))
  have t : X = M.empty := eqSub (fun t h => (p (v t h).1).elim) (subNil _)
  change read M d.μ X = _
  rw [t,d.m.1.2.1]

theorem root_bad_union (r : borelReadback (atWord d (emptyWord M))) :
    zeroEvent M d.μ (fun x => ∃ i : N M, rootMiss d (qRead M i.v) (observes d x)) := by
  apply null_ex d.m (root_bank_code d)
  intro i
  let q := qRead M i.v
  have v := pull_borel d.e (root_test d q).borel
  have e := event_congr (P:=fun x => rootMiss d q (observes d x))
    (fun u => root_bank_code d (Num.const i) u) v (fun x => by
      have c : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
      rw [pull_mem,view_eq,tapeSet_real (root_test d q).code,and_iff_right c]
      rfl)
  unfold zeroEvent
  rw [e]
  exact ⟨v,root_miss_null d r q⟩

end IU881.Freeze
