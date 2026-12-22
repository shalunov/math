module
public import StrictTraceSheets16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial MeasureTheory Matrix
open scoped Classical ComplexConjugate
namespace EAC.ResultI.StrictCone.Trace16
open Normal14
variable {d n r:ℕ}
abbrev Marking (d n:ℕ):=Fin n→Vec d × ℂ→ℂ
def coordsAlong (Z:Marking d n) (s:Vec d→ℂ) (i:Fin n) (x:Vec d):ℂ:=Z i (x,s x)
theorem along_congr (Z:Marking d n) {s t:Vec d→ℂ} {x:Vec d} (e:s=ᶠ[𝓝 x] t) (i):
    coordsAlong Z s i=ᶠ[𝓝 x] coordsAlong Z t i:=e.mono fun _ h=>congrArg (fun a=>Z i (_,a)) h
theorem form_germ (P:Matrix (Fin r) (Fin n) ℂ) {s t:Fin n→Vec d→ℂ} {x:Vec d}
    (he:∀i,s i=ᶠ[𝓝 x] t i) (v:Fin r→Vec d):invariantForm P s x v=invariantForm P t x v:=by
  simp only [invariantForm_apply]
  congr 1;ext a b;apply Finset.sum_congr rfl;intro i _
  rw [(he i).fderiv_eq,(he i).self_of_nhds]
theorem cof_germ (P:Matrix (Fin (r+1)) (Fin n) ℂ) {s t:Fin n→Vec d→ℂ} {x:Vec d}
    (he:∀i,s i=ᶠ[𝓝 x] t i) (v:Fin (r+1)→Vec d) (j):
    cofactorFlux P s v j x=cofactorFlux P t v j x:=by
  rw [cofactorFlux,cofactorFlux,form_germ (fun a i=>P a.succ i) he,form_germ P he]
  have height:logHeight (P 0) s x=logHeight (P 0) t x:=by
    unfold logHeight;apply Finset.sum_congr rfl;intro i _;rw [(he i).self_of_nhds]
  rw [height]
def traceMass (p:Polynomial (BP d)) (Z:Marking d n) (P:Matrix (Fin d) (Fin n) ℂ) (x:Vec d):ℝ:=
  ∑z∈roots p x,‖invariantForm P (coordsAlong Z (rootSheet p x z)) x axis‖^2
def traceCof (p:Polynomial (BP (d+1))) (Z:Marking (d+1) n) (P:Matrix (Fin (d+1)) (Fin n) ℂ)
    (j:Fin (d+1)) (x:Vec (d+1)):ℂ:=∑z∈roots p x,cofactorFlux P (coordsAlong Z (rootSheet p x z)) axis j x
def finiteReg (p:Polynomial (BP d)) (Z:Marking d n) (U:Set (Vec d)):Prop:=
  ∀x∈U,∀z,(spec p x).eval z=0→(spec p x).derivative.eval z≠0 ∧ ∀i,AnalyticAt ℂ (Z i) (x,z) ∧ Z i (x,z) ≠ 0
theorem sum_partial {ι:Type} [Fintype ι] (f:ι→Vec d→ℂ) (x v:Vec d)
    (df:∀i,DifferentiableAt ℝ (f i) x):dZ (fun y=>∑i,f i y) x v=∑i,dZ (f i) x v:=by
  have dz:HasFDerivAt (fun y=>∑i,f i y) (∑i,fderiv ℝ (f i) x) x:=HasFDerivAt.fun_sum fun i _=>(df i).hasFDerivAt
  simp only [dZ,dz.fderiv,_root_.sum_apply,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_div]

theorem traced_divergence (p:Polynomial (BP (d+1))) (mon:p.Monic) (deg:0<p.natDegree)
    (Z:Marking (d+1) n) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (U:Set (Vec (d+1))) (op:IsOpen U)
    (reg:finiteReg p Z U) {x} (hx:x∈U):
    ContinuousAt (traceMass p Z P) x ∧ (∀j,ContDiffAt ℝ 1 (traceCof p Z P j) x) ∧
      ∑j,(-1:ℂ)^j.val*dZ (traceCof p Z P j) x (axis j)=(traceMass p Z P x:ℂ):=by
  obtain ⟨J,s,sx,near⟩:=local_trace p mon deg (fun _ _=> (0:ℝ)) (fun _ _ _ _=>rfl)
    U op (fun y hy z hz=>(reg y hy z hz).1) x hx
  let g (i:↥J):=coordsAlong Z (s i)
  have props:=near.self_of_nhds
  have rt (i:J):(spec p x).eval (s i x)=0:=by
    apply (mem_roots (show spec p x≠0 from (mon.map _).ne_zero)).mp
    apply Multiset.mem_toFinset.mp;change s i x∈roots p x
    rw [props.2.1];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have good (i:J) (k:Fin n):AnalyticAt ℂ (g i k) x ∧ g i k x≠0:=
    ⟨by change AnalyticAt ℂ ((Z k) ∘ (fun y=>(y,s i y))) x;exact ((reg x hx _ (rt i)).2 k).1.comp (f:=fun y=>(y,s i y)) (analyticAt_id.prod (props.1 i)),((reg x hx _ (rt i)).2 k).2⟩
  let F (i:↥J) (j:Fin (d+1)):=cofactorFlux P (g i) axis j
  have cf (i:↥J) (j):AnalyticAt ℝ (F i j) x:=
    analytic_cofactor_flux P _ axis j x (fun k=>(good i k).1) (fun k=>(good i k).2)
  have mm:traceMass p Z P=ᶠ[𝓝 x] (fun y=>∑i,‖invariantForm P (g i) y axis‖^2):=by
    filter_upwards [near] with y h
    rw [traceMass,h.2.1,Finset.sum_image fun _ _ _ _ e=>h.2.2.1 e]
    apply Finset.sum_congr rfl;intro i _;rw [form_germ P (along_congr Z (h.2.2.2.1 i))]
  have cc (j):traceCof p Z P j=ᶠ[𝓝 x] (fun y=>∑i,F i j y):=by
    filter_upwards [near] with y h
    rw [traceCof,h.2.1,Finset.sum_image fun _ _ _ _ e=>h.2.2.1 e]
    exact Finset.sum_congr rfl fun i _=>cof_germ P (along_congr Z (h.2.2.2.1 i)) axis j
  have cm (i:J):ContinuousAt (fun y=>‖invariantForm P (g i) y axis‖^2) x:=
    (analytic_log_coefficient P _ axis x (fun k=>(good i k).1) (fun k=>(good i k).2)).continuousAt.norm.pow 2
  have cf1 (i:↥J) (j:Fin (d+1)):ContDiffAt ℝ 1 (F i j) x:=(cf i j).contDiffAt
  refine ⟨ContinuousAt.congr_of_eventuallyEq (by fun_prop (disch:=exact cm _)) mm,fun j=>
    ContDiffAt.congr_of_eventuallyEq (by fun_prop (disch:=exact cf1 _ _)) (cc j),?_⟩
  have diff (j):dZ (traceCof p Z P j) x (axis j)=∑i,dZ (F i j) x (axis j):=by
    rw [←sum_partial (fun i=>F i j) x (axis j) (fun i=>(cf i j).differentiableAt),dZ,dZ,(cc j).fderiv_eq]
  simp_rw [diff,Finset.mul_sum];rw [Finset.sum_comm,mm.self_of_nhds,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _=>volume_flux_identity P _ axis x (fun k=>(good i k).1) (fun k=>(good i k).2)
end EAC.ResultI.StrictCone.Trace16
end
