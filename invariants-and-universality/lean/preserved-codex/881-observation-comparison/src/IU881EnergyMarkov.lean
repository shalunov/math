import IU881CappedMeans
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

def barrier (m : N M) := qDiv (qOne M) (dyQ m 0)

theorem capped_top (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (m k : N M) (z : Real M)
    (v : cutHas (pathSum J k z) (barrier m)) : cappedTotal J m k z = CutOne M := by
  have a := (path_sum_rails c p k).cut z
  have s := mulRight (rationalCut_mem _) a (mesh_mem m) (rational_cut_below_positive a v)
  rw [cutMul_comm a (mesh_mem m),mesh,barrier,cut_mul_rational,
    rationalCut_congr (q_mul_div_cancel (qOne M) (dyQ m 0))] at s
  exact ite_eq_left s

theorem path_markov (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (l : FiniteCutLaw M μ)
    (e : M.mem E (ActualBorel M))
    (h : M.sub (CountableCutSum M (meanRow J μ E)) (CutOne M))
    (m k : N M) (x : M.mem X (ActualBorel M)) (u : M.sub X E)
    (g : ∀ z : Real M, M.mem z.v X → cutHas (pathSum J k z) (barrier m)) :
    M.sub (read M μ X) (mesh m) := by
  have a := capped_unit c p m k
  have t := cutOne_mem M
  have eq := (rail_between a l x t t (fun z v => by
    rw [capped_top c p m k z (g z v)]; exact ⟨subId _,subId _⟩)).1
  rw [unitMul (l.1.2 _ x)] at eq
  have i : Maps M M.omega (NumberCuts M) (meanRow J μ E) := (mean_table c p l e).1
  exact subChain eq (subChain (finite_mono (rail_finite a l) e x u)
    (subChain (capped_mean c p l e m k) (weakMul (mesh_mem m) (sumTo_mem i k)
      (fun _ v => h _ ((countableCutSum_has _ _).mpr ⟨k,v⟩)))))

def overEvery (J : N M → Real M → M.obj) (z : Real M) :=
  ∀ i : N M, ∃ k, cutHas (pathSum J k z) (qRead M i.v)

theorem over_test (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) : BTest M (overEvery J) := by
  have t : tapeSequence M (fun i z => ∃ k, cutHas (pathSum J k z) (qRead M i.v)) := by
    intro Γ A i y u v
    apply D.exN
    exact (qReadV u.v).up.mem (pathSumV c (Num.norm (V.last A)) v.up)
  apply test_all t
  intro i
  exact test_ex (J:=fun k z => cutHas (pathSum J k z) (qRead M i.v))
    (fun k v => (V.const _).mem (pathSumV c k v)) (fun k => (path_sum_rails c p k).has _)

theorem over_null (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (l : BorelProbability M μ)
    (e : M.mem E (ActualBorel M))
    (h : M.sub (CountableCutSum M (meanRow J μ E)) (CutOne M)) :
    read M μ (TapeMeet M E (tapeSet M (overEvery J))) = M.empty := by
  let X := TapeMeet M E (tapeSet M (overEvery J))
  have y := over_test c p
  have x : M.mem X (ActualBorel M) := borel_meet e y.borel
  have a := l.1.2 _ x
  apply numerical_cut_ext a (numerical_zero M)
  intro q
  let m := q.den
  let r := barrier m
  let A := fun k => TapeMeet M X (tapeSet M (fun z => cutHas (pathSum J k z) r))
  have f : wordTable M (ActualBorel M) A :=
    word_table (vTapeMeet (V.const X) (vcut (V.const _) ((V.const (qCode r)).mem
      (pathSumV c (Num.norm (V.root M)).up (RV.view (V.last _))))))
      (fun k => borel_meet x ((path_sum_rails c p k).test r))
  have mem (k : N M) (t) : M.mem t (read M (wordGraph M A) k.v) ↔
      M.mem t X ∧ cutHas (pathSum J k (view M t)) r := by
    rw [f.2,tapeMeet_spec,tapeSet_mem ((path_sum_rails c p k).has r).code]
    exact and_congr_right fun v => and_iff_right (((actualBorel_spec _).mp x).1 t v)
  have inc : Increasing M (wordGraph M A) := by
    intro i j w t v
    obtain ⟨s,g⟩ := (mem i t).mp v
    exact (mem j t).mpr ⟨s,path_sum_inc c p _ w _ g⟩
  have cov (t) : M.mem t X ↔ ∃ i : N M, M.mem t (read M (wordGraph M A) i.v) := by
    refine ⟨fun u => ?_,fun ⟨i,v⟩ => ((mem i t).mp v).1⟩
    have g := ((tapeSet_mem y.code _).mp ((tapeMeet_spec _ _ _).mp u).2).2 (cp r.num r.den)
    change ∃ i, cutHas (pathSum J i (view M t)) (qRead M (qCode r)) at g
    rw [qRead_code] at g
    obtain ⟨i,z⟩ := g
    exact ⟨i,(mem i t).mpr ⟨u,z⟩⟩
  have v := probability_continuity_below l _ _ f.1 x inc cov
  have s : M.sub (read M μ X) (mesh m) := by
    apply v.2.2 _ (mesh_mem m)
    intro k
    rw [values_read]
    apply path_markov c p (prob_finite_cut l) e h m k (f.1.2 _ k.ok)
    · exact fun t u => ((tapeMeet_spec _ _ _).mp ((mem k t).mp u).1).1
    intro z u
    have w := ((mem k _).mp u).2
    rwa [view_eq] at w
  exact iff_of_false (fun w => qLt_irrefl (dyQ m 0) ((rationalCut_has _ _).mp
    (s _ (numerical_cut_down a w (mesh_small q))))) (M.empty_spec _)

end IU881.Freeze
