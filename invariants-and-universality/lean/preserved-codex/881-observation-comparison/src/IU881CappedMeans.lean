import IU881SeriesRails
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

variable {J : N M → Real M → M.obj}

def cappedTotal (J : N M → Real M → M.obj) (m k : N M) (z : Real M) :=
  capOne M (CutMul M (mesh m) (pathSum J k z))

theorem mesh_unit (m : N M) : M.sub (mesh m) (CutOne M) := by
  have u := grid_le_one m (Sle.mpr (pow_pos m))
  rwa [grid_next] at u

theorem capped_code (c : RailBank M J) (m : N M) : RailBank M (cappedTotal J m) :=
  fun i v => capV (vCutOp true (V.const _) (pathSumV c i v))

theorem capped_unit (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (m k : N M) :
    UnitRail M (cappedTotal J m k) :=
  cap_unit ((fixedRails (mesh_mem m)).mul (path_sum_rails c p k))

theorem capped_succ (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (m k : N M) (z : Real M) :
    M.sub (cappedTotal J m k z) (cappedTotal J m (S k) z) ∧
    M.sub (cappedTotal J m (S k) z)
      (CutAdd M (CutMul M (mesh m) (J k z)) (cappedTotal J m k z)) := by
  have t := mesh_mem m
  have a := (path_sum_rails c p k).cut z
  have b := (p k).r.cut z
  have v := cutMul_mem t b
  have u := cutMul_mem t a
  have s := (capped_unit c p m k).b z
  have g := (capped_unit c p m (S k)).b z
  unfold cappedTotal at *
  rw [path_sum_step c p,cut_left_distrib t a b]
  refine ⟨le_cap s (subChain (cap_le _) (cut_add_increasing u v)),?_⟩
  have kc := (capped_unit c p m k).r.cut z
  unfold cappedTotal at kc
  rw [cutAdd_comm v kc]
  by_cases h : M.sub (CutOne M) (CutMul M (mesh m) (pathSum J k z))
  · rw [show capOne M (CutMul M (mesh m) (pathSum J k z)) = CutOne M from ite_eq_left h]
    rw [path_sum_step c p,cut_left_distrib t a b] at g
    exact subChain g (cut_add_increasing (cutOne_mem _) v)
  rw [show capOne M (CutMul M (mesh m) (pathSum J k z)) = CutMul M (mesh m) (pathSum J k z) from ite_eq_right h]
  exact cap_le _

def meanRow (J : N M → Real M → M.obj) (μ E : M.obj) :=
  wordGraph M (fun k => railIntegral (J k) μ E)

theorem capped_mean (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (l : FiniteCutLaw M μ)
    (e : M.mem E (ActualBorel M)) (m k : N M) :
    M.sub (railIntegral (cappedTotal J m k) μ E)
      (CutMul M (mesh m) (SumTo M (meanRow J μ E) k)) := by
  have w := mean_table c p l e
  have b : Maps M M.omega (NumberCuts M) (meanRow J μ E) := w.1
  have t := mesh_mem m
  have r := mesh_unit m
  apply D.ind (r:=fun i => M.sub (railIntegral (cappedTotal J m i) μ E)
    (CutMul M (mesh m) (SumTo M (meanRow J μ E) i))) _ _ _ k
  · have i := Num.norm (V.root M)
    exact dsub (railIntegralV (H:=fun t => cappedTotal J m (asN M t)) μ (V.const E)
      (capped_code c m i.up.up.up (RV.view (V.last _))))
      (vCutOp true (V.const _) (vSumTo (V.const _) i))
  · have h := rail_between (capped_unit c p m 0) l e (numerical_zero M) (numerical_zero M)
      (fun z _ => by
        refine ⟨subNil _,subChain (cap_le _) ?_⟩
        rw [pathSum,riseRow,sumTo_zero (path_row c p z).1,cut_mul_zero t]
        exact subId _)
    rw [sumTo_zero b,cut_mul_zero t,← cut_mul_zero (l.1.2 _ e),cutMul_comm (l.1.2 _ e) (numerical_zero M)]
    exact h.2
  intro i ih
  have q : UnitRail M (fun z : Real M => mesh m) := ⟨fixedRails t,fun _ => r⟩
  have s := q.mul (p i)
  have h := rail_ordered_add_bound (capped_unit c p m i) s (capped_unit c p m (S i))
    l e (capped_succ c p m i)
  have f := (rail_scale_bounds (p i) s l e t t r (fun _ _ => ⟨subId _,subId _⟩)).2
  have z : read M (meanRow J μ E) i.v = railIntegral (J i) μ E := w.2 _
  rw [sumTo_succ b,cutAdd_comm (sumTo_mem b i) (b.2 _ i.ok),z,
    cut_left_distrib t (rail_cut (p i).r l e) (sumTo_mem b i)]
  exact subChain h (cut_add_mono (rail_cut s.r l e) (rail_cut (capped_unit c p m i).r l e)
    (cutMul_mem t (rail_cut (p i).r l e)) (cutMul_mem t (sumTo_mem b i)) f ih)

end IU881.Freeze
