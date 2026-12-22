module
public import ECCountUniformZeroFloor16
public import StrictPhysicalResidualTest16
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Metric MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15 StrictCone Freeze15 EACJensen16.OldGrowth
variable {n:ℕ}{V:Set (Point n)}
theorem fixed_zero_depth (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    : ∃U:Set (Vec 2),IsOpen U ∧ imagCenter v∈U ∧∀p:Polynomial (CoordRing (addClosure V)),p≠0→∃m:ℕ,∀K⊆U,IsCompact K→
      Tendsto (fun t:ℂ=>volume {x∈K | ‖clockRead (addClosure V) p t (restored w t x)‖≤exp (-(m:ℝ)*(1+log ‖t‖⁻¹))})
        (𝓝[≠] 0) (𝓝 0):=by
  obtain ⟨U,op,mem,fixed⟩:=fixed_zero_floor sf w base v vi
  obtain ⟨r,rp,hol⟩:=physical_product_near (w.hol _ vi)
  refine ⟨U∩ball (imagCenter v) r,op.inter isOpen_ball,⟨mem,mem_ball_self rp⟩,?_⟩
  intro p pn
  obtain ⟨m,f,nf,low⟩:=fixed p pn
  refine ⟨m,?_⟩
  intro K sub cmp
  apply small_sets cmp.isClosed.measurableSet cmp.measure_lt_top.ne
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp),self_mem_nhdsWithin] with t ht nt
    let rd:=fun x:Vec 2=>clockRead (addClosure V) p t (restored w t x)
    have ct:ContinuousOn rd K:=by
      intro y hy
      have a:=read_analytic w (show t≠0 from nt) (hol t ht y (sub hy).2)
      have hh:AnalyticAt ℂ rd y:=by
        apply Finset.analyticAt_fun_sum
        intro i hi
        exact ((view_analytic _ _).comp a).fun_mul analyticAt_const
      exact hh.continuousAt.continuousWithinAt
    let L:=exp (-(m:ℝ)*(1+log ‖t‖⁻¹))
    exact (ct.norm.preimage_isClosed_of_isClosed cmp.isClosed (isClosed_Iic (a:=L))).measurableSet
  · exact fun _ x mem=>mem.1
  · have ae:∀ᵐx:Vec 2,MvPolynomial.eval x f≠0:=generic_polynomial_ae 2 (fun _=>volume) f nf
    filter_upwards [ae] with x nx
    by_cases hx:x∈K
    · filter_upwards [low x (sub hx).1 nx,self_mem_nhdsWithin] with t ht nt
      exact fun h=>(not_le_of_gt ((log_depth_le_power m nt).trans_lt ht)) h.2
    · exact Eventually.of_forall fun _ h=>hx h.1
end EAC.ResultI.Weighted15.Block16
end
