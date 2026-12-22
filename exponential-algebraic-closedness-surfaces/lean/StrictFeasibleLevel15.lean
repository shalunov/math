module
public import StrictRetainedCells15
public import StrictSelectedLift15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform StrictCone StrictCone.Freeze15
variable {n d k a:ℕ} {J:Type} [Fintype J]
theorem scaled_width (M:ℕ) (K R:ℝ) (rp:0<R):R^M * width M K R=K*displacement M R:=by
  have n: R^M≠0:=pow_ne_zero _ rp.ne'
  unfold width displacement;field_simp
  <;>ring
theorem normalized_feasible (P:J→Tropical.Cell (Space k)) (F:ℝ×Space k→Space a) (r:Space k)
    (cd:ContDiffAt ℝ 1 F (0,r)) (zero:F (0,r)=0) (M:ℕ) (mp:0<M)
    (dim:Tropical.PureDim (F:=Space a) P) (bal:Tropical.Balanced P) {C:ℝ} (cp:0<C)
    (bound:Tropical.Bound P (realJac F (0,r)) C)
    (v:Space k) (ray:∀s:ℝ,0≤s→v+s • r∈Tropical.retained P (realJac F (0,r)))
    (A:Rows k n) (base:Fin d→Fin k) (b:Space d) (basezero:∀i,r (base i)=0)
    (f:Vec (d+1)→Vec n)
    (realize:∀ᶠ z in 𝓝 ((0:ℝ),r),z.1≠0→F z=0→
      ∀i,(addMap A (f (plotPoint b z.1⁻¹ (fun i=>z.2 (base i)))) i).re=z.1⁻¹^M*z.2 i):
    ∃K:ℝ,0<K ∧∃cells:Cells k,
      (∀l:ℝ,0<l→∀x,cells.contains l x ↔ x∈Tropical.scale l (Tropical.retained P (realJac F (0,r)))) ∧
      (Correction.mk M mp K b r A base cells).feasible f:=by
  obtain ⟨K,Kp,zeros⟩:=level_from_ray P F r cd zero M mp dim bal cp bound v ray
  obtain ⟨cells,eq⟩:=encoded_retained P (realJac F (0,r))
  refine ⟨K,Kp,cells,eq,?_⟩
  let D:=Correction.mk M mp K b r A base cells
  change D.feasible f
  obtain ⟨s,sp,works⟩:=Metric.mem_nhds_iff.mp realize
  have ts:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  filter_upwards [zeros,(width_zero M mp K).eventually_lt_const sp,ts.eventually (ball_mem_nhds (0:ℝ) sp),eventually_gt_atTop (1:ℝ)] with R ys small time big
  have rp:0<R:=zero_lt_one.trans big
  have lp:0<Real.log R:=Real.log_pos big
  have wp:0<width M K R:=by dsimp [width];positivity
  obtain ⟨y,cell,near,root⟩:=ys
  let w:Space d:=fun j=>y (base j)/width M K R
  have each (i:Fin k):|y i-r i|≤width M K R:=(show |y i-r i|≤‖y-r‖ by simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (y-r) i).trans near
  have wbox:inBox w:=by
    intro i;change |y (base i)/width M K R|≤1;rw [abs_div,abs_of_pos wp,div_le_one wp]
    simpa only [basezero,sub_zero] using each (base i)
  have wval (j):width M K R*w j=y (base j):=by dsimp [w];field_simp
  have pa:D.arg R w=plotPoint b R (fun j=>y (base j)):=by
    change plotPoint b R (fun j=>width M K R*w j)=_
    simp only [wval]
  have hit:((R⁻¹,y):ℝ×Space k)∈ball (0,r) s:=max_lt time (lt_of_le_of_lt (show dist y r≤_ by rwa [dist_eq_norm]) small)
  have real := works hit (inv_ne_zero rp.ne') root
  have re (i):(addMap A (f (D.arg R w)) i).re=R^M*y i:=by rw [pa];simpa only [inv_inv] using real i
  refine ⟨w,wbox,?_,?_,?_⟩
  · change cells.contains (Real.log R) (fun i=>(addMap A (f (D.arg R w)) i).re)
    simp_rw [re];apply (eq _ lp _).2
    obtain ⟨p,pm,yp⟩:=cell
    refine ⟨p,pm,?_⟩;funext i
    change Real.log R*p i=R^M*y i
    rw [←yp];change Real.log R*p i=R^M*((Real.log R/R^M)*p i)
    field_simp
  · intro i;change |(addMap A (f (D.arg R w)) i).re-R^M*r i|≤K*displacement M R
    rw [re,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg rp.le M),←scaled_width M K R rp]
    exact mul_le_mul_of_nonneg_left (each i) (pow_nonneg rp.le _)
  · intro i;change (addMap A (f (D.arg R w)) (base i)).re=R^M*(width M K R*w i)
    rw [re,wval]
end EAC.ResultI.Phase15
end
