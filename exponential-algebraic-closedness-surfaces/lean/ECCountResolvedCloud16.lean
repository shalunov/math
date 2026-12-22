module
public import ECCountAngularCloud16
public import OrdinaryProperFrame16
@[expose] public section
noncomputable section
open scoped ENNReal
open Set Filter Topology Metric MeasureTheory Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.General16 Normal14
variable {d n:ℕ}
theorem scaled_real (N:Matrix (Fin d) (Fin n) ℝ){m:ℕ}(mp:0<m){y:Vec n}(ty:Torus y)(r:Space d)
    (level:logvec (monMap (roundedRows N m) y)=(m:ℝ)•r):
    (realRowsAt N m).mulVec (logvec y)=r:=by
  rw [Ordinary16.log_mon _ ty] at level
  funext j;have h:=congrFun level j;rw [realRows_coord] at h
  change (∑i,(roundedRows N m j i:ℝ)/(m:ℝ)*logvec y i)=r j
  simp_rw [div_mul_eq_mul_div];rw [←Finset.sum_div]
  apply (div_eq_iff (by exact_mod_cast mp.ne' : (m:ℝ)≠0)).mpr
  simpa [wt,mul_comm,Pi.smul_apply,smul_eq_mul] using h

theorem rounded_im_limit (N:Matrix (Fin d) (Fin n) ℝ)(a:ℕ→ℕ)(atop:Tendsto a atTop atTop)
    (y:ℕ→Vec n)(tor:∀ᶠ i in atTop,Torus (y i)){z:Space d}
    (w:Tendsto (fun i=>gridCenter (a i) (branchKey (roundedRows N (a i)) (y i))) atTop (𝓝 z)):
    Tendsto (fun i=>(realRowsAt N (a i)).mulVec (argvec (y i))) atTop (𝓝 ((2*Real.pi)•z)):=by
  apply tendsto_pi_nhds.mpr;intro j
  have p:=atop.eventually_gt_atTop 0
  have val:= (tendsto_pi_nhds.mp w j).const_mul (2*Real.pi)
  have den:Tendsto (fun i=>(1:ℝ)/(a i)) atTop (𝓝 0):=tendsto_one_div_atTop_nhds_zero_nat.comp atop
  let ang(i):=((monMap (roundedRows N (a i)) (y i) j).arg/(a i:ℝ))
  have van:Tendsto ang atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun _=>norm_nonneg _) _
      (show Tendsto (fun i=>Real.pi*(1/(a i:ℝ))) atTop (𝓝 0) by simpa using den.const_mul Real.pi)
    filter_upwards [p] with i _;simp only [ang,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (a i):(0:ℝ)≤a i)]
    rw [mul_one_div];exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by positivity)
  have eq:= (tor.and p).mono fun i h=>true_angle N h.2 h.1 j
  apply Filter.Tendsto.congr' (eq.mono fun _ h=>h.symm)
  simpa only [add_zero,Pi.smul_apply,smul_eq_mul] using val.add van

/-- Positive measure of normalized winding limits, uniformly for EVERY
prescribed real target and along ANY cofinal sequence of denominators.
All underlying samples are genuine points of one irreducible component. -/
theorem physical_angle_cloud {W:Set (Point n)}(cl:ClosedG W)(fixed:∀p∈W,p.1=0)(upper:¬AtLeast W Prod.snd (d+1))
    {J:Type} [Fintype J](E:J→Set (Point n))(ec:∀j,ClosedG (E j))(small:∀j,¬AtLeast (E j) Prod.snd d)
    (N:Matrix (Fin d) (Fin n) ℝ)(U:Set (Space d))(op:IsOpen U)(ne:U.Nonempty)(sp:U⊆N.mulVec '' Trop W):
    ∃A⊆W,Model A d ∧∀(r:Space d)(l:ℕ→ℕ),Tendsto l atTop atTop→
    ∃Q:Set (Space d),0<volume Q ∧∀z∈Q,∃φ:ℕ→ℕ,Tendsto φ atTop atTop ∧∃y:ℕ→Vec n,
       (∀ᶠ i in atTop,(0,y i)∈A ∧(∀j,(0,y i)∉E j) ∧ (realRowsAt N (l (φ i))).mulVec (logvec (y i))=r) ∧
       Tendsto (fun i=>(realRowsAt N (l (φ i))).mulVec (argvec (y i))) atTop (𝓝 ((2*Real.pi)•z)):=by
  classical
  obtain ⟨A,sub,mod,D,K,dp,kp,occ⟩:=physical_grid_density cl fixed upper E ec small N U op ne sp
  refine ⟨A,sub,mod,fun r l top=>?_⟩
  let prop (i:ℕ)(s:Finset (Vec n)):= (∀y∈s,(0,y)∈A ∧ (∀j,(0,y)∉E j) ∧(realRowsAt N (l i)).mulVec (logvec y)=r) ∧
    ((l i)/D)^d≤K*(s.image (branchKey (roundedRows N (l i)))).card
  have exist:∀ᶠ i in atTop,∃s,prop i s:=by
    filter_upwards [top.eventually occ,top.eventually_gt_atTop 0] with i hi ip
    obtain ⟨u,_,ur,s,good,grow⟩:=hi ((l i:ℝ)•r)
    refine ⟨s,fun y ys=>?_,grow⟩
    obtain ⟨ha,he,hit⟩:=good y ys
    exact ⟨ha,he,scaled_real N ip (mod.closed.1 _ ha) r (by rw [hit,ur])⟩
  let samples (i:ℕ):Finset (Vec n):=if h:∃s,prop i s then h.choose else ∅
  have good:∀ᶠ i in atTop,prop i (samples i):=exist.mono (fun i h=>by simpa [samples,h] using h.choose_spec)
  let b (i:ℕ):= (samples i).image (branchKey (roundedRows N (l i)))
  obtain ⟨R,bd⟩:=branch_box N
  refine ⟨gridCluster l b,cluster_mass dp kp l top b ⟨R,?_⟩ (good.mono fun i h=>h.2),fun z hz=>?_⟩
  · filter_upwards [good,top.eventually_gt_atTop 0] with i gi ip a mem
    obtain ⟨y,ys,rfl⟩:=Finset.mem_image.mp mem
    exact bd _ ip y (mod.closed.1 _ (gi.1 y ys).1)
  obtain ⟨φ,pt,a,am,tnd⟩:=cluster_sequence top b hz
  choose y ys yy using fun i=>Finset.mem_image.mp (am i)
  have ok:=pt.eventually good
  refine ⟨φ,pt,y,ok.mono (fun i h=>h.1 _ (ys i)),rounded_im_limit N (l∘φ) (top.comp pt) y
    (ok.mono fun i h=>mod.closed.1 _ (h.1 _ (ys i)).1) ?_⟩
  simpa only [Function.comp_apply,yy] using tnd
end EAC.ResultI.Phase15
end


