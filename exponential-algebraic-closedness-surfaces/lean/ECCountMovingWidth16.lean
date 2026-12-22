module
public import ECCountPhysicalMassFinite16
public import ECCountSparseAction16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Block16 Leaf16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n k:ℕ}{V:Set (Point n)}
theorem source_width_collar (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃r>0,∃c≥0,∀ᶠY:ℝ in atTop,∀{k:ℕ}(e:Fin k↪Fin n),(∀i,scaleWeights w (e i)=w.b)→
      ∀(S:Finset (Row k))(ne:S.Nonempty){d N C:ℕ},
      (∀u∈S,(∑j,|u j|)*((d+1:ℕ):ℤ)≤(C:ℤ)*N)→∀x∈ball (planeCenter v) r,
      |sourceHeight w (selectRows e*w.U) S ne Y x|≤c*C*N/(d+1):=by
  let base:ℂ×Vec 2:=(0,imagCenter v)
  let c:=‖w.s base‖+1
  have loc:∀ᶠp in 𝓝 base,‖w.s p‖<c:=(w.hol _ vi).continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by dsimp [c,base];linarith))
  obtain ⟨r,rp,localBound⟩:=eventually_nhds_iff_ball.mp loc
  refine ⟨r,rp,c,by dsimp [c];positivity,?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1.eventually (ball_mem_nhds _ rp),eventually_gt_atTop (0:ℝ)] with Y tc yp
  intro k e wt S ne d N C wid x xm
  have xm':pairVec x∈ball (imagCenter v) r:=(pairVec_center v ▸ pairVec_dist x (planeCenter v)).trans_lt xm
  have all:‖w.s (chartClock Y,pairVec x)‖≤c:=(localBound _ (by
    rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨tc,xm'⟩)).le
  obtain ⟨a,as,eq⟩:=Finset.exists_mem_eq_sup' ne (fun a:Row k=>(lin a (addMap (selectRows e*w.U) (restored w (chartClock Y) (pairVec x)))).re)
  have eq':sourceHeight w (selectRows e*w.U) S ne Y x=(lin a (selectedSignal w e (chartClock Y) (pairVec x))).re:=by
    unfold sourceHeight newtonMax;rw [eq];simpa only [chartClock,inv_inv] using principal_slot_height w e w.b wt (Y⁻¹) (inv_pos.mpr yp) (pairVec x) a
  rw [eq',le_div_iff₀ (by positivity:0<(d:ℝ)+1)]
  have mass:(∑j,|(a j:ℝ)|)*(d+1:ℕ)≤(C:ℝ)*N:=by exact_mod_cast wid a as
  have linb:=lin_abs_width a (selectedSignal w e (chartClock Y) (pairVec x)) (fun i=>(norm_le_pi_norm _ (e i)).trans all)
  have cp:0≤c:=by dsimp [c];positivity
  push_cast at mass
  nlinarith [mul_le_mul_of_nonneg_right linb (show 0≤(d:ℝ)+1 by positivity),mul_le_mul_of_nonneg_left mass cp]
theorem PatchBank.bounded_action {f:Plane→ℂ}{U T:Set Plane}(B:PatchBank f U)(tm:MeasurableSet T)
    {χ:Plane→ℝ}(su:tsupport χ⊆T){k L:ℝ}(kp:0≤k)(lp:0≤L)
    (lev:∀x v,|curveLevi χ x v|≤k*‖v‖^2)(H:Plane→ℝ)(bound:∀x∈T,|H x|≤L):
    ENNReal.ofReal |∫x,H (B.point x)*curveLevi χ (B.point x) (B.vel x) ∂B.paramVolume| ≤ENNReal.ofReal (L*k)*B.area T:=by
  have bd:=B.excess_bound (E:=∅) MeasurableSet.empty tm su kp lp lp lev H (fun _=>0)
    (fun x m _=>by simpa only [sub_zero] using bound x m.2) (fun x m=>by simpa only [sub_zero] using bound x m.2)
  simp only [sub_zero,measure_empty,mul_zero,add_zero] at bd
  have raw:=enorm_integral_le_lintegral_enorm (μ:=B.paramVolume) (fun x=>H (B.point x)*curveLevi χ (B.point x) (B.vel x))
  simpa only [Real.enorm_eq_ofReal_abs] using raw.trans (by simpa only [Real.enorm_eq_ofReal_abs] using bd)
end EAC.ResultI.Weighted15.Divisor16
end
