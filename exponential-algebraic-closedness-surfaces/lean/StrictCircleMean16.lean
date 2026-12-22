module
public import StrictNewtonSheets16
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Cauchy
abbrev rad:ℝ:=1/2
abbrev Circle:=↥(sphere (0:ℂ) rad)
def extC (f:C(Circle,ℂ)) (z:ℂ):ℂ:=if h:z∈sphere (0:ℂ) rad then f ⟨z,h⟩ else 0
theorem extC_on (f:C(Circle,ℂ)) (z:Circle):extC f z.val=f z:=dif_pos z.property
theorem extC_ct (f:C(Circle,ℂ)):ContinuousOn (extC f) (sphere (0:ℂ) rad):=by
  rw [continuousOn_iff_continuous_domRestrict,show (sphere (0:ℂ) rad).domRestrict (extC f)=f from funext (extC_on f)]
  exact f.continuous
def raw (f:C(Circle,ℂ)):=Real.circleAverage (extC f) 0 rad
theorem mean_bound (f:C(Circle,ℂ)):‖raw f‖≤‖f‖:=by
  apply Real.norm_circleAverage_le_circleAverage_norm.trans
  apply Real.circleAverage_mono_on_of_le_circle ((extC_ct f).norm.circleIntegrable (by norm_num [rad]))
  intro z hz
  have h:z∈sphere (0:ℂ) rad:=by simpa [rad] using hz
  rw [extC_on f ⟨z,h⟩];apply f.norm_coe_le_norm
def meanLinear : C(Circle,ℂ) →ₗ[ℂ] ℂ where
  toFun:=raw
  map_add' f g:=by
    rw [raw,raw,raw,←Real.circleAverage_add ((extC_ct f).circleIntegrable (by norm_num [rad]))
      ((extC_ct g).circleIntegrable (by norm_num [rad]))]
    apply Real.circleAverage_congr_sphere;intro z hz
    have h:z∈sphere (0:ℂ) rad:=by simpa [rad] using hz
    simp only [Pi.add_apply,Pi.smul_apply,extC,h,dite_true,ContinuousMap.add_apply,ContinuousMap.smul_apply]
  map_smul' a f:=by
    change raw (a • f)=a • raw f
    rw [raw,raw,←Real.circleAverage_smul]
    apply Real.circleAverage_congr_sphere;intro z hz
    have h:z∈sphere (0:ℂ) rad:=by simpa [rad] using hz
    simp only [Pi.add_apply,Pi.smul_apply,extC,h,dite_true,ContinuousMap.add_apply,ContinuousMap.smul_apply]
def mean:C(Circle,ℂ)→L[ℂ]ℂ:=meanLinear.mkContinuous 1 (fun f=>by rw [one_mul];exact mean_bound f)
theorem mean_eq {f:C(Circle,ℂ)} {g:ℂ→ℂ} (eq:∀x:Circle,f x=g x.val):
    mean f=Real.circleAverage g 0 rad:=by
  change Real.circleAverage (extC f) 0 rad=_
  apply Real.circleAverage_congr_sphere;intro z hz
  have h:z∈sphere (0:ℂ) rad:=by simpa [rad] using hz
  exact (extC_on f ⟨z,h⟩).trans (eq ⟨z,h⟩)

theorem circle_ne (t:Circle):t.val≠0:=by
  have n:=mem_sphere_zero_iff_norm.mp t.2;intro e;rw [e,norm_zero] at n;norm_num [rad] at n
theorem circle_inside (t:Circle):t.val∈Branch.disk 1:=by
  refine ⟨mem_ball_zero_iff.mpr ?_,circle_ne _⟩;rw [mem_sphere_zero_iff_norm.mp t.2];norm_num [rad]

/-- Cauchy's circle formula for a bounded holomorphic punctured-disc
function, evaluated off the single missing point, without a chosen extension. -/
theorem disk_formula {f:ℂ→ℂ} {M:ℝ} (an:∀z∈Branch.disk 1,DifferentiableAt ℂ f z)
    (bd:∀z∈Branch.disk 1,‖f z‖≤M) {x:ℂ} (nx:x≠0) (small:‖x‖<rad) :
    Real.circleAverage (fun w=>(w/(w-x))*f w) 0 rad=f x:=by
  let g:=Function.update f 0 (limUnder (𝓝[≠] (0:ℂ)) f)
  have gd:DifferentiableOn ℂ g (ball 0 1):=Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 zero_lt_one)
    (fun z hz=>(an z hz).differentiableWithinAt) ⟨M,by rintro _ ⟨z,hz,rfl⟩;exact bd z hz⟩
  have sm:closedBall (0:ℂ) |rad|⊆ball 0 1:=closedBall_subset_ball (by norm_num [rad])
  have a:Real.circleAverage (fun w=>((w-(0:ℂ))/(w-x)) • g w) 0 rad=g x:=
    circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable countable_empty
      (gd.continuousOn.mono sm)
      (fun z hz=>(gd z (sm (ball_subset_closedBall hz.1))).differentiableAt
        (isOpen_ball.mem_nhds (sm (ball_subset_closedBall hz.1))))
      (by simpa [mem_ball_zero_iff,rad] using small)
  rw [show g x=f x from Function.update_of_ne nx ..] at a
  apply Eq.trans _ a;apply Real.circleAverage_congr_sphere;intro w hw
  have hs:w∈sphere (0:ℂ) rad:=by simpa [rad] using hw
  simp [g,Function.update_of_ne (circle_ne ⟨w,hs⟩),smul_eq_mul]

end EAC.ResultI.Toric16.Cauchy
end
