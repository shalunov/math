import IU881FirstHits

/-! On the disjoint first-hit graph the countable integral of the
stopped price is exactly the marked mass. Bounds on all hit prices
give the corresponding integrated inequalities. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500
variable {G B μ L R T U : M.obj} {p : Real M} {P : N M → Prop}

theorem scaled_sum_le (l : Maps M M.omega (NumberCuts M) L)
    (r : Maps M M.omega (NumberCuts M) R) (t : M.mem T (NumberCuts M)) (u : M.mem U (NumberCuts M))
    (b : ∀ j : N M, M.sub (CutMul M T (read M L j.v)) (CutMul M U (read M R j.v))) :
    M.sub (CutMul M T (CountableCutSum M L)) (CutMul M U (CountableCutSum M R)) := by
  have h (n : N M) : M.sub (CutMul M T (SumTo M L n)) (CutMul M U (SumTo M R n)) := by
    apply D.ind (r:=fun i => M.sub (CutMul M T (SumTo M L i)) (CutMul M U (SumTo M R i))) _ _ _ n
    · have i := Num.norm (V.root M)
      exact dsub (vCutOp true (V.const _) (vSumTo (V.const _) i))
        (vCutOp true (V.const _) (vSumTo (V.const _) i))
    · rw [sumTo_zero l,sumTo_zero r,cut_mul_zero t,cut_mul_zero u]
      exact fun _ i => i
    intro i ih
    have a := l.2 _ i.ok
    have c := r.2 _ i.ok
    rw [sumTo_succ l,sumTo_succ r,cut_left_distrib t (sumTo_mem l _) a,
      cut_left_distrib u (sumTo_mem r _) c]
    exact cut_add_mono (cutMul_mem t (sumTo_mem l _)) (cutMul_mem t a)
      (cutMul_mem u (sumTo_mem r _)) (cutMul_mem u c) ih (b i)
  intro x k
  have s := countableCutSum_mem l
  have y := qCode_read (((numerical_cut_spec _).mp (cutMul_mem t s)).1 x k)
  have z : cutHas (CutMul M T (CountableCutSum M L)) (qRead M x) := by rwa [cutHas,y]
  obtain ⟨a,c,e,f,g⟩ := (cutMul_has t s _).mp z
  obtain ⟨i,hc⟩ := (countableCutSum_has _ _).mp f
  have v := h i _ ((cutMul_has t (sumTo_mem l i) _).mpr ⟨a,c,e,hc,g⟩)
  rw [← y]
  exact cut_left_scale_mono u (sumTo_mem r i) (countableCutSum_mem r)
    (fun j q => (countableCutSum_has _ _).mpr ⟨i,q⟩) _ v

def stoppedWeights (M : Model.{u}) (G B μ : M.obj) (P : N M → Prop) (a : N M) :=
  wordGraph M (fun w => CutMul M (read M μ (stopCell M G B P w)) (prediction M G B μ a w))

theorem inactive_mark {w : N M} (G B : M.obj) (a : N M) (h : ¬ firstTest P w) :
    stopJoint M G B P a w = M.empty := by
  apply M.ext
  intro z
  rw [stopJoint,tapeMeet_spec,stopCell,ite_eq_right h]
  exact ⟨And.right,fun k => (M.empty_spec z k).elim⟩

theorem stopped_value (m : NativeFair M μ) (e : obstructs p G B) (P : N M → Prop) (a w : N M) :
    CutMul M (read M μ (stopCell M G B P w)) (prediction M G B μ a w) =
      read M μ (stopJoint M G B P a w) := by
  by_cases h : firstTest P w
  · rw [stopJoint,stopCell,ite_eq_left h]
    exact (prediction_spec m e a w).2.2.2.1
  rw [inactive_mark G B a h,stopCell,ite_eq_right h,m.1.2.1,
    cutMul_comm (numerical_zero M) (prediction_spec m e a w).1,cut_mul_zero (prediction_spec m e a w).1]

theorem stopped_graph (m : NativeFair M μ) (e : obstructs p G B) (d : LocalPred M P) (a : N M) :
    stoppedWeights M G B μ P a = Values M μ (wordGraph M (stopJoint M G B P a)) := by
  have i := Num.norm (V.root M)
  have f := stopJoint_table e d a
  have g := probability_values_maps m.1 f.1
  have h (w : N M) : M.mem (CutMul M (read M μ (stopCell M G B P w))
      (prediction M G B μ a w)) (NumberCuts M) := by
    rw [stopped_value m e,← f.2 w,← values_read]
    exact g.2 _ w.ok
  have v := word_table (vCutOp true ((V.const μ).rd (stopCellV G B d i))
    (predictionV _ _ _ (Num.const a) i)) h
  apply maps_ext v.1 g
  intro t y
  let w : N M := ⟨t,y⟩
  exact (v.2 w).trans ((stopped_value m e P a w).trans
    ((congrArg (read M μ) (f.2 w).symm).trans (values_read μ _ w).symm))

theorem stopped_integral (m : NativeFair M μ) (e : obstructs p G B) (d : LocalPred M P) (a : N M) :
    Maps M M.omega (NumberCuts M) (stoppedWeights M G B μ P a) ∧
    CountableCutSum M (stoppedWeights M G B μ P a) =
      read M μ (marked M a (hitSet M G B P)) := by
  rw [stopped_graph m e d]
  have f := (stopJoint_table e d a).1
  exact ⟨probability_values_maps m.1 f,
    (m.1.2.2.2 _ f (stopJoint_disjoint e d a)).symm.trans (congrArg (read M μ) (stopJoint_union e d a))⟩

theorem hit_low (m : NativeFair M μ) (e : obstructs p G B) (d : LocalPred M P)
    (a : N M) (u : M.mem U (NumberCuts M)) (b : ∀ w, P w → M.sub (prediction M G B μ a w) U) :
    M.sub (read M μ (marked M a (hitSet M G B P))) (CutMul M U (read M μ (hitSet M G B P))) := by
  have f := stop_table e d
  have g := stopJoint_table e d a
  have r := probability_values_maps m.1 f.1
  have l := probability_values_maps m.1 g.1
  have z := m.1.2.2.2 _ f.1 (stop_disjoint e d)
  have y := (stopped_integral m e d a).2
  rw [stopped_graph m e d] at y
  rw [← y,hitSet,z,← cut_mul_one (countableCutSum_mem l),
    cutMul_comm (countableCutSum_mem l) (cutOne_mem M)]
  apply scaled_sum_le l r (cutOne_mem M) u
  intro w
  rw [cutMul_comm (cutOne_mem M) (l.2 _ w.ok),cut_mul_one (l.2 _ w.ok),
    cutMul_comm u (r.2 _ w.ok),values_read,values_read,g.2,f.2]
  by_cases h : firstTest P w
  · rw [← stopped_value m e]
    have t := m.1.1.2 _ (show M.mem (stopCell M G B P w) (ActualBorel M) from
      by rw [← f.2 w]; exact f.1.2 _ w.ok)
    exact cut_left_scale_mono t (prediction_spec m e a w).1 u (b w h.2.1)
  rw [inactive_mark G B a h,m.1.2.1]
  exact fun j x => (M.empty_spec j x).elim

theorem hit_high (m : NativeFair M μ) (e : obstructs p G B) (d : LocalPred M P)
    (a : N M) (u : M.mem U (NumberCuts M)) (b : ∀ w, P w → M.sub U (prediction M G B μ a w)) :
    M.sub (CutMul M U (read M μ (hitSet M G B P))) (read M μ (marked M a (hitSet M G B P))) := by
  have f := stop_table e d
  have g := stopJoint_table e d a
  have r := probability_values_maps m.1 f.1
  have l := probability_values_maps m.1 g.1
  have z := m.1.2.2.2 _ f.1 (stop_disjoint e d)
  have y := (stopped_integral m e d a).2
  rw [stopped_graph m e d] at y
  rw [← y,hitSet,z,← cut_mul_one (countableCutSum_mem l),
    cutMul_comm (countableCutSum_mem l) (cutOne_mem M)]
  apply scaled_sum_le r l u (cutOne_mem M)
  intro w
  rw [cutMul_comm (cutOne_mem M) (l.2 _ w.ok),cut_mul_one (l.2 _ w.ok),
    cutMul_comm u (r.2 _ w.ok),values_read,values_read,g.2,f.2]
  by_cases h : firstTest P w
  · rw [← stopped_value m e]
    have t := m.1.1.2 _ (show M.mem (stopCell M G B P w) (ActualBorel M) from
      by rw [← f.2 w]; exact f.1.2 _ w.ok)
    exact cut_left_scale_mono t u (prediction_spec m e a w).1 (b w h.2.1)
  rw [stopCell,ite_eq_right h,m.1.2.1,cutMul_comm (numerical_zero M) u,cut_mul_zero u]
  exact fun j x => (M.empty_spec j x).elim

end IU881.Freeze
