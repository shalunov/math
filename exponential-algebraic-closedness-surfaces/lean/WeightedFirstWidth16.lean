module
public import WeightedCountedPrice16
public import StrictFirstTrackHeight16
public import ECCountPhysicalEnvelope16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open StrictCone StrictCone.Freeze15 Block16 Leaf16.First EACJensen16.OldGrowth EACJensen16.Raw16 Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}
theorem slow_width (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(ord:RowBudget w A w.a):
    ∃r>0,∃j>0,∀ᶠY:ℝ in atTop,∀S:Finset (Row k),∀ne:S.Nonempty,∀{d N C:ℕ},
      (∀u∈S,(∑i,|u i|)*((d+1:ℕ):ℤ)≤(C:ℤ)*N)→∀x∈ball (planeCenter v) r,
      |unscaledHeight w A S ne (chartClock Y) x / Y^w.a|≤j*C*N/(d+1):=by
  obtain ⟨j,jp,near⟩:=size_of_rows w A w.a ord _ vi
  obtain ⟨r,rp,run⟩:=eventually_nhds_iff_ball.mp near
  refine ⟨r,rp,j,jp,?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1.eventually (ball_mem_nhds _ rp),eventually_gt_atTop (1:ℝ)] with Y ct yl
  have yp:=zero_lt_one.trans yl
  have nt:chartClock Y≠0:=by apply norm_pos_iff.mp;rw [chartClock_spec yp];positivity
  intro S ne d N C wid x hx
  have loc:(chartClock Y,pairVec x)∈ball ((0:ℂ),imagCenter v) r:=by
    rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨ct,(pairVec_center v ▸ pairVec_dist x (planeCenter v)).trans_lt hx⟩
  let z:=addMap A (jointPhysical w (vecClock (chartClock Y,x)))
  obtain ⟨a,ai,att⟩:=S.exists_mem_eq_sup' ne (fun i=>(lin i z).re)
  have bd:=run _ loc nt (by rw [chartClock_spec yp];exact inv_le_one_of_one_le₀ yl.le)
  simp only [chartClock_spec yp,inv_pow,inv_inv] at bd
  have le:=lin_abs_width a z bd
  have wi:(∑i,|(a i:ℝ)|)*((d:ℝ)+1)≤(C:ℝ)*N:=by exact_mod_cast wid a ai
  change |S.sup' ne (fun i=>(lin i z).re)/Y^w.a|≤_
  rw [att,abs_div,abs_of_pos (pow_pos yp _),div_le_div_iff₀ (pow_pos yp _) (by positivity:0<(d:ℝ)+1)]
  have l:=mul_le_mul_of_nonneg_right le (show 0≤(d:ℝ)+1 by positivity)
  have u:=mul_le_mul_of_nonneg_right wi (show 0≤j*Y^w.a by positivity)
  nlinarith
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
