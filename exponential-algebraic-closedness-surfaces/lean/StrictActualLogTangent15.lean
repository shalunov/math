module
public import StrictLogarithmicRank15
public import StrictAnalyticImmersion14
public import StrictSliceExceptional15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial Metric
open scoped Classical
namespace EAC.ResultI.StrictCone
open Normal14
variable {d : ℕ} {V W : Set (Point (d+2))} {R : Point (d+2) → Prop}

/-- A full-dimensional immersed local logarithmic chart on W whose tangent
space intersects the prescribed additive tangent H trivially. -/
def LogTransverseAt (W : Set (Point (d+2))) (H : Submodule ℂ (Vec (d+2))) (w : Point (d+2)) :=
  ∃ (p : Vec d) (s : Vec d → Vec (d+2)), AnalyticAt ℂ s p ∧
    (∀ᶠ t in 𝓝 p, Mero.moved w (s p) (s t)∈W) ∧
    Function.Injective (fderiv ℂ s p) ∧ Disjoint (fderiv ℂ s p).toLinearMap.range H

theorem transverse_on_chart {J:Type} [Countable J] (hc : ClosedG W) (fix : ∃z,∀w∈W,w.1=z)
    (H : Submodule ℂ (Vec (d+2))) (a : Point (d+2)) (ha:a∈W) (chart:AnalyticImmersionAt d W a)
    (Q : J → MvPolynomial (Signals (d+2)) ℂ) (nz : ∀j,eval (signals a) (Q j) ≠0)
    (isolate : ∀ w∈W,(∀j,eval (signals w) (Q j)≠0) → ArcIsolatedAt W H w) :
    ∃w∈W,(∀j,eval (signals w) (Q j)≠0) ∧ LogTransverseAt W H w := by
  obtain ⟨φ,ph,aφ,win,ih⟩ := chart
  obtain ⟨C,c⟩ := H.exists_isCompl
  let π := (C.projection H c.symm).toContinuousLinearMap
  have ker : π.toLinearMap.ker=H := Submodule.ker_projection c.symm
  let s := sheetLog a ∘ φ
  have ts := hc.1 a ha
  have az : AnalyticAt ℂ s 0 := by
    have an := sheetLog_analytic aφ (ph.symm ▸ ts)
    rwa [ph] at an
  have injnear : ∀ᶠ t in 𝓝 (0:Vec d), Function.Injective (fderiv ℂ φ t) := by
    obtain ⟨_,_,_,_,_,_,_,_,low⟩ := analytic_rank_coordinates aφ
    filter_upwards [low] with t ht
    apply (rank_eq_iff_injective _).mp
    rw [(rank_eq_iff_injective _).mpr ih] at ht
    exact le_antisymm (fderiv ℂ φ t).toLinearMap.finrank_range_le ht
  obtain ⟨ε,pos,nb⟩ := Metric.mem_nhds_iff.mp (aφ.eventually_analyticAt.and
    (az.eventually_analyticAt.and (win.and injnear)))
  let B := ball (0:Vec d) ε
  have op : IsOpen B := isOpen_ball
  have ne : (0:Vec d)∈B := mem_ball_self pos
  let Z (j:J) (v:Vec d) := eval (signals (φ v)) (Q j)
  have za (j:J) : AnalyticOnNhd ℂ (Z j) B := fun v hv =>
    analytic_eval_family (analytic_signal (nb hv).1 (hc.1 _ (nb hv).2.2.1)) (Q j)
  have zn (j:J) : Z j 0≠0 := by change eval (signals (φ 0)) (Q j) ≠0; rw [ph]; exact nz j
  have an : AnalyticOnNhd ℂ (π ∘ s) B := fun v hv=>(π.analyticAt _).comp (nb hv).2.1
  obtain ⟨p,hp,good,upper⟩ := generic_maximal_rank op (convex_ball _ _).isPreconnected ne Z za zn _ an
  have pw := (nb hp).2.2.1
  have loc : ∀ᶠ t in 𝓝 p,φ t∈W := (show ∀ᶠ t in 𝓝 p,t∈B from op.mem_nhds hp).mono fun _ h=>(nb h).2.2.1
  have inj := rank_from_isolation H π ker hc fix a ts φ p (nb hp).1 loc (nb hp).2.2.2
    (isolate _ pw good) (nb hp).2.1 upper
  have diff := π.hasFDerivAt.comp p (nb hp).2.1.differentiableAt.hasFDerivAt
  change Function.Injective (fderiv ℂ (π ∘ s) p) at inj
  rw [diff.fderiv] at inj
  obtain ⟨z,fix⟩ := fix
  refine ⟨φ p,pw,good,p,s,(nb hp).2.1,?_,fun _ _ eq => inj (congrArg π eq),?_⟩
  · filter_upwards [loc] with t ht
    rw [show Mero.moved (φ p) (s p) (s t)=φ t from
      sheetLog_moved a _ _ ts (hc.1 _ pw) (hc.1 _ ht) ((fix _ pw).trans (fix _ ht).symm)]
    exact ht
  · apply Submodule.disjoint_def.mpr
    rintro b ⟨v,rfl⟩ hb
    have eq : π (fderiv ℂ s p v)=0 := (ker.symm ▸ hb : fderiv ℂ s p v∈π.toLinearMap.ker)
    have vz : v=0 := inj (eq.trans (map_zero (π.comp (fderiv ℂ s p))).symm)
    rw [vz,map_zero]

end EAC.ResultI.StrictCone
end
