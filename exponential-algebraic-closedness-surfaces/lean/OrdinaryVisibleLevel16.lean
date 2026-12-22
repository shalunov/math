module
public import OrdinaryTrueLevel16
public import ECCountCanonicalVisible16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Count.HP Count.HP.Geo Return14 Freeze15 Freeze15.Rows Phase15 FlatSlice16 EAC.Tropical
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
/-- The ordinary nonlinear equation and the actual (not linearized) physical values;
the stronger selected visible carrier stays attached to the same point. -/
theorem CoordinatesAt.feasible_visible (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b))
    {S Γ:Set (WeightCone (n-B.h))}(sub:S⊆Γ)(reach:PhysicalReach S C.anchor C.N C.read.ker)
    (cells:Cells (n-B.h))(eq:∀l:ℝ,0<l→∀x,cells.contains l x ↔ x∈Tropical.scale l Γ):
    ∃K:ℝ,0<K ∧ let D:=Correction.mk L.m L.pos K C.v C.anchor F.S (fun j=>(C.e j).val) cells
    ∀ᶠ R:ℝ in atTop,∃v,inBox v ∧ D.level R v ((L.physical∘C.G) (D.arg R v)) ∧
       realVector (addMap F.S ((L.physical∘C.G) (D.arg R v)))∈Tropical.scale (Real.log R) S:=by
  obtain ⟨R,rc,rs,⟨z,rz⟩,H,hp,mv⟩:=reach
  obtain ⟨K,Kp,zo⟩:=C.true_level an rc z rz hp mv
  have zeros:∀ᶠ t:ℝ in atTop,∃y∈Tropical.scale (Real.log t/t^L.m) S,‖y-C.anchor‖≤width L.m K t ∧ C.gap (t⁻¹,y)=0:=zo.mono fun t ht=>by
    obtain ⟨y,ys,dt,root⟩:=ht
    exact ⟨y,(image_mono rs) ys,dt,root⟩
  let f:=L.physical∘C.G
  have realize:=C.realize_level
  have basezero(j:Fin 2):C.anchor (C.e j).val=0:=congrFun C.rread j
  refine ⟨K,Kp,?_⟩
  let D:=Correction.mk L.m L.pos K C.v C.anchor F.S (fun j=>(C.e j).val) cells
  change ∀ᶠ R:ℝ in atTop,∃v,inBox v ∧ D.level R v (f (D.arg R v)) ∧ _
  obtain ⟨s,sp,works⟩:=Metric.mem_nhds_iff.mp realize
  have ts:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  filter_upwards [zeros,(width_zero L.m L.pos K).eventually_lt_const sp,ts.eventually (ball_mem_nhds (0:ℝ) sp),eventually_gt_atTop (1:ℝ)] with R ys small time big
  have rp:0<R:=zero_lt_one.trans big
  have lp:0<Real.log R:=Real.log_pos big
  have wp:0<width L.m K R:=by dsimp [width];positivity
  obtain ⟨y,cell,near,root⟩:=ys
  let w:WeightCone 2:=fun j=>y ((C.e j).val)/width L.m K R
  have each (i:Fin (n-B.h)):|y i-C.anchor i|≤width L.m K R:=(show |y i-C.anchor i|≤‖y-C.anchor‖ by simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (y-C.anchor) i).trans near
  have wbox:inBox w:=by
    intro i;change |y ((C.e i).val)/width L.m K R|≤1;rw [abs_div,abs_of_pos wp,div_le_one wp]
    simpa only [basezero,sub_zero] using each ((C.e i).val)
  have wval (j):width L.m K R*w j=y ((C.e j).val):=by dsimp [w];field_simp
  have pa:D.arg R w=plotPoint C.v R (fun j=>y ((C.e j).val)):=by
    change plotPoint C.v R (fun j=>width L.m K R*w j)=_
    simp only [wval]
  have hit:((R⁻¹,y):ℝ×WeightCone (n-B.h))∈ball (0,C.anchor) s:=max_lt time (lt_of_le_of_lt (show dist y C.anchor≤_ by rwa [dist_eq_norm]) small)
  have real := works hit (inv_ne_zero rp.ne') root
  have re (i):(addMap F.S (f (D.arg R w)) i).re=R^L.m*y i:=by
    rw [pa];change (addMap F.S ((L.physical∘C.G) (plotPoint C.v R (C.read y))) i).re = _
    simpa only [inv_inv] using real i
  have lifted:(fun i=>R^L.m*y i)∈Tropical.scale (Real.log R) S:=by
    obtain ⟨p,pm,yp⟩:=cell
    refine ⟨p,pm,?_⟩;funext i
    change Real.log R*p i=R^L.m*y i
    rw [←yp];change Real.log R*p i=R^L.m*((Real.log R/R^L.m)*p i);field_simp
  refine ⟨w,wbox,⟨?_,?_,?_⟩,?_⟩
  · change cells.contains (Real.log R) (fun i=>(addMap F.S (f (D.arg R w)) i).re)
    simp_rw [re];apply (eq _ lp _).2
    exact Set.image_mono sub lifted
  · intro i;change |(addMap F.S (f (D.arg R w)) i).re-R^L.m*C.anchor i|≤K*displacement L.m R
    rw [re,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg rp.le L.m),←scaled_width L.m K R rp]
    exact mul_le_mul_of_nonneg_left (each i) (pow_nonneg rp.le _)
  · intro i;change (addMap F.S (f (D.arg R w)) ((C.e i).val)).re=R^L.m*(width L.m K R*w i)
    rw [re,wval]
  · change (fun i=>(addMap F.S (f (D.arg R w)) i).re)∈Tropical.scale (Real.log R) S
    simpa only [re] using lifted
end EAC.ResultI.StrictCone.OrdLift16
end
