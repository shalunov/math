module
public import ECCountSparseDivisor16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem region_le_tested {f g:Plane→ℂ}{X:Set Plane}{χ:Plane→ℝ}
    (cap:∀x∈X,1≤χ x): fullRegionMass f g X≤fullTestedMass f g (fun x=>ENNReal.ofReal (χ x)):=by
  let H(x:Plane):ℝ≥0∞:=ENNReal.ofReal (χ x)*(fullMass f g x:ℝ≥0∞)
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p:=fun x=>x∈X)) H)
  apply ENNReal.tsum_le_tsum;intro x;change (fullMass f g x.val:ℝ≥0∞)≤_ * _
  simpa only [one_mul,mul_one,mul_comm (fullMass f g x.val:ℝ≥0∞)] using mul_le_mul_right (show 1≤ENNReal.ofReal (χ x.val) from by exact_mod_cast (ENNReal.ofReal_le_ofReal (cap x.val x.property))) (fullMass f g x.val:ℝ≥0∞)
def enclosingTest (v:Fin 2→ℝ)(r:ℝ)(rp:0<r):ContDiffBump (planeCenter v):=
  ⟨2*r,3*r,by positivity,by linarith⟩
theorem enclosing_properties (v:Fin 2→ℝ)(r:ℝ)(rp:0<r):
    let χ:=enclosingTest v r rp
    ContDiff ℝ 2 (χ:Plane→ℝ) ∧ HasCompactSupport (χ:Plane→ℝ) ∧ (∀x,0≤χ x) ∧ tsupport (χ:Plane→ℝ)⊆closedBall (planeCenter v) (3*r) ∧
    ∀x:Plane,pairVec x∈ball (StrictCone.Freeze15.imagCenter v) (2*r)→1≤χ x:=by
  intro χ
  refine ⟨χ.contDiff,χ.hasCompactSupport,fun _=>χ.nonneg,?_,?_⟩
  · rw [χ.tsupport_eq];exact Subset.rfl
  · intro x xm
    apply le_of_eq;apply Eq.symm;apply χ.one_of_mem_closedBall
    change dist x (planeCenter v)≤2*r
    have hx:=vec_pair_distance (pairVec x) (pairVec (planeCenter v))
    simp only [Block16.to_ofPhys] at hx
    rw [hx,pairVec_center];exact xm.le
end EAC.ResultI.Weighted15.Divisor16
end
