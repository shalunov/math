module
public import ECCountPhysicalWidth16
public import ECCountPlaneRoot16
@[expose] public section
noncomputable section
set_option maxHeartbeats 550000
open Set Filter Topology Metric MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Block16 StrictCone StrictCone.Freeze15
variable {n:ℕ}{V:Set (Point n)}
theorem absolute_newton_action (w:WeightedContact V)(K:Set (Vec 2))(ck:IsCompact K)(inc:K⊆w.O)
    (χ:Plane→ℝ)(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ):
    ∃c≥0,∀{k:ℕ}(e:Fin k↪Fin n)(S:Finset (Row k))(ne:S.Nonempty){d N C:ℕ},
    (∀u∈S,(∑j,|u j|)*((d+1:ℕ):ℤ)≤(C:ℤ)*N)→∀(T:Set Plane),MeasurableSet T→tsupport χ⊆T→
    (∀p∈T,pairVec p∈K)→∀{f:Plane→ℂ}{Y:Set Plane}(B:PatchBank f Y),
    ENNReal.ofReal |∫x,newtonMax S ne (selectedSignal w e 0 (pairVec (B.point x)))*
      curveLevi χ (B.point x) (B.vel x) ∂B.paramVolume| ≤ENNReal.ofReal (c*C*N/(d+1))*B.area T:=by
  obtain ⟨b,bp,width⟩:=uniform_width_on w K ck inc
  obtain ⟨a,ap,lev⟩:=spatial_levi_bound sc hc
  refine ⟨a*b,mul_nonneg ap bp,?_⟩;intro k e S ne d N C wid T tm sub kin f Y B
  let H(p:Plane):=newtonMax S ne (selectedSignal w e 0 (pairVec p))
  let L:ℝ:=b*C*N/(d+1)
  have lp:0≤L:=by dsimp [L];positivity
  have cap(p:Plane)(m:p∈T):|H p|≤L:=by
    apply (le_div_iff₀ (by positivity:0<(d:ℝ)+1)).mpr
    exact_mod_cast width e S ne wid (pairVec p) (kin p m)
  have bd:=B.excess_bound (E:=∅) MeasurableSet.empty tm sub ap lp lp lev H (fun _=>0) (fun p m _=>by simpa only [sub_zero] using cap p m.2) (fun p m=>by simpa only [sub_zero] using cap p m.2)
  simp only [sub_zero,measure_empty,mul_zero,add_zero] at bd
  have bound := enorm_integral_le_lintegral_enorm (μ:=B.paramVolume) (fun x=>H (B.point x)*curveLevi χ (B.point x) (B.vel x))
  simp only [Real.enorm_eq_ofReal_abs] at bound
  apply bound.trans
  convert bd using 3 <;> dsimp [L] <;> ring
end EAC.ResultI.Weighted15.Divisor16
end
