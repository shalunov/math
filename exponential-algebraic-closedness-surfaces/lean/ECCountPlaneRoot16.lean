module
public import ECCountOriginalFastDeficit16
public import ECCountPrintedMaxUpper16
public import WeightedGeometricTail16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16
theorem vec_pair_distance (x y:Vec 2):dist (toPhys x) (toPhys y)=dist x y:=by
  apply le_antisymm
  · change max (dist (x 0) (y 0)) (dist (x 1) (y 1))≤dist x y
    exact max_le (dist_le_pi_dist ..) (dist_le_pi_dist ..)
  · simpa only [of_toPhys] using pairVec_dist (toPhys x) (toPhys y)
theorem pair_root_transfer (f g:Vec 2→ℂ)(x:Plane)(δ:ℝ)
    (hit:∃y:Vec 2,dist y (pairVec x)≤δ ∧ f y=0 ∧g y=0 ∧∀ᶠu in 𝓝 y,f u=0→g u=0→u=y):
    ∃y:Plane,dist x y≤δ∧f (pairVec y)=0 ∧g (pairVec y)=0 ∧
      ∀ᶠu in 𝓝 y,f (pairVec u)=0→g (pairVec u)=0→u=y:=by
  obtain ⟨p,d,fz,gz,iso⟩:=hit
  have eq:=vec_pair_distance p (pairVec x)
  rw [to_ofPhys,dist_comm (toPhys p) x] at eq
  refine ⟨toPhys p,eq.trans_le d,by simpa,by simpa,?_⟩
  have cont:Tendsto pairVec (𝓝 (toPhys p)) (𝓝 p):=by simpa only [of_toPhys] using (pairVec_analytic (toPhys p)).continuousAt.tendsto
  filter_upwards [cont.eventually iso] with z near
  intro a b;simpa only [to_ofPhys] using congrArg toPhys (near a b)
end EAC.ResultI.Weighted15.Divisor16
end
