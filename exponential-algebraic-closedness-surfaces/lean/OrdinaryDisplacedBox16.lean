module
public import StrictAllBranches14
public import StrictFullTrace14
public import StrictPhysicalContact14
public import StrictRegularTop14
public import TropicalPowerSign15
public import StrictRationalTransverse14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
variable {n k:ℕ} {X:Set (Vec n)} {W:Set (Point n)}
theorem rows_re (A:Rows k n)(x:Vec n):realRows A (realVector x)=realVector (integralRows A x):=by
  ext i
  simp [realVector,realRows_coord,wt,integralRows_apply,addMap,lin,Complex.mul_re]

def shiftBase (A:Rows 2 n)(v:WeightCone n)(y:Vec 2)(t:ℂ):Vec 2:=y-t • integralRows A (liftWeight v)
def chartAt (A:Rows 2 n)(s:Vec 2→Vec n)(v:WeightCone n)(y:Vec 2)(t:ℂ):=s (shiftBase A v y t)
def displaced (A:Rows 2 n)(s:Vec 2→Vec n)(v:WeightCone n)(y:Vec 2)(t:ℂ):Vec n:=chartAt A s v y t+t • liftWeight v
theorem shift_cont (A:Rows 2 n):Continuous (fun z:WeightCone n × (WeightCone 2 × ℂ)=>shiftBase A z.1 (imaginaryBase z.2.1) z.2.2):=by
  have ct:Continuous (liftWeight (n:=n)):=by unfold liftWeight;fun_prop
  unfold shiftBase;exact (continuous_imaginaryBase.comp (continuous_fst.comp continuous_snd)).sub
    ((continuous_snd.comp continuous_snd).smul ((integralRows A).continuous_of_finiteDimensional.comp (ct.comp continuous_fst)))
theorem displaced_right {A:Rows 2 n}{O:Set (Vec 2)}{s:Vec 2→Vec n}(br:BranchOver X A O s)
    {v:WeightCone n}{y:Vec 2}{t:ℂ} (inside:shiftBase A v y t∈O): integralRows A (displaced A s v y t)=y:=by
  rw [displaced,map_add,map_smul]
  have b:integralRows A (chartAt A s v y t)=shiftBase A v y t:=(integralRows_apply ..).trans (br _ inside).2.2.1
  rw [b,shiftBase,sub_add_cancel]

/-- An actual displaced ordinary contact box, for a displacement outside
any prescribed finite list of proper linear spaces (more generally in any
dense set). All points use the same honest holomorphic inverse. The base
parameters and the complex displacement time range independently. -/
theorem good_displaced_box (hx:ClosedPrime X) (dim:¬AtLeast X id 3) (gd:GoodDirection W X)
    (D:Set (WeightCone n)) (den:Dense D):
    ∃(A:Rows 2 n) (O:Set (Vec 2)) (s:Vec 2→Vec n),Indep A ∧ Dominant X (addMap A) ∧ IsOpen O ∧ BranchOver X A O s ∧
    ∃v∈D,∃a:WeightCone 2,∃r:ℝ,0<r ∧ ∀y∈ball a r,∀t∈ball (1:ℂ) r,
      t.re≠0 ∧ shiftBase A v (imaginaryBase y) t∈O ∧ chartAt A s v (imaginaryBase y) t≠0 ∧
      realVector (displaced A s v (imaginaryBase y) t)∈RegularFlat W A:=by
  obtain ⟨A,hi,dom,⟨w,reg⟩,b,O,oo,bo,s,br⟩:=good_direction_has_branch hx dim gd
  have din:Dense (({0}:Set (WeightCone 2))ᶜ):=by simpa using (dense_compl_space (⊥:Submodule ℝ (WeightCone 2)) bot_ne_top)
  obtain ⟨a,ao,an⟩:=din.inter_open_nonempty (imaginaryBase ⁻¹' O) (oo.preimage continuous_imaginaryBase) ⟨b,bo⟩
  have nz:imaginaryBase a≠0:=by
    intro h;apply an;apply funext;intro i
    have:=congrArg Complex.im (congrFun h i);simpa [imaginaryBase] using this
  let q:=s (imaginaryBase a)
  have qr:integralRows A q=imaginaryBase a:=(integralRows_apply ..).trans (br _ ao).2.2.1
  have qn:q≠0:=by intro z;exact nz (qr.symm.trans (z ▸ map_zero _))
  let v0:=w-realVector q
  let z0:WeightCone n × (WeightCone 2 × ℂ):=(v0,a,1)
  let B:=fun z:WeightCone n × (WeightCone 2 × ℂ)=>shiftBase A z.1 (imaginaryBase z.2.1) z.2.2
  have rw0:realRows A w=0:=funext fun i=>(realRows_coord ..).trans ((reg.2.self_of_nhds.mp reg.1) i)
  have vr:realRows A v0=0:=by dsimp only [v0];rw [map_sub,rw0,rows_re,qr];ext i;simp [realVector,imaginaryBase]
  have vb:integralRows A (liftWeight v0)=0:=by rw [rows_lift,vr];rfl
  have b0:B z0=imaginaryBase a:=by change _-(1:ℂ)•integralRows A (liftWeight v0)=_;rw [vb,smul_zero,sub_zero]
  have bmem:B z0∈O:=by rw [b0];exact ao
  have localB:∀ᶠz in 𝓝 z0,B z∈O:=(shift_cont A).continuousAt.eventually (oo.mem_nhds bmem)
  have cs:ContinuousAt (s∘B) z0:=((br _ bmem).1.continuousAt).comp (shift_cont A).continuousAt
  let G:=fun z:WeightCone n × (WeightCone 2 × ℂ)=>displaced A s z.1 (imaginaryBase z.2.1) z.2.2
  have cg:ContinuousAt G z0:=by
    have ct:Continuous (liftWeight (n:=n)):=by unfold liftWeight;fun_prop
    exact cs.add (((continuous_snd.comp continuous_snd).smul (ct.comp continuous_fst)).continuousAt)
  have g0:realVector (G z0)=w:=by
    change realVector ((s (B z0))+(1:ℂ)•liftWeight v0)=_
    rw [b0,one_smul];ext i;simp [realVector,liftWeight,v0,q]
  have cr:Continuous (realVector (n:=n)):=by unfold realVector;fun_prop
  have tg:Tendsto (realVector∘G) (𝓝 z0) (𝓝 w):=by
    have h:ContinuousAt (realVector∘G) z0:=cr.continuousAt.comp cg
    simpa only [Function.comp_apply,g0] using h.tendsto
  have event:∀ᶠz in 𝓝 z0, (z.2.2).re≠0 ∧ B z∈O ∧ s (B z)≠0 ∧ realVector (G z)∈RegularFlat W A:=by
    have t:Continuous (fun z:WeightCone n × (WeightCone 2 × ℂ)=>z.2.2.re):=Complex.continuous_re.comp (continuous_snd.comp continuous_snd)
    have sn:(s∘B) z0≠0:=by simpa only [Function.comp_apply,b0] using qn
    filter_upwards [t.continuousAt.eventually_ne (show z0.2.2.re≠0 from one_ne_zero),localB,cs.eventually_ne sn,tg.eventually (locally_full_flat reg)] with z nz h s0 w0
    refine ⟨nz,h,s0,w0 ?_⟩
    change realRows A (realVector (G z))=0
    rw [rows_re,show integralRows A (G z)=imaginaryBase z.2.1 from displaced_right br h]
    ext i;simp [realVector,imaginaryBase]
  obtain ⟨r,rp,rb⟩:=Metric.mem_nhds_iff.mp event
  obtain ⟨v,vm,vd⟩:=den.inter_open_nonempty (ball v0 r) isOpen_ball ⟨v0,mem_ball_self rp⟩
  refine ⟨A,O,s,hi,dom,oo,br,v,vd,a,r,rp,fun y hy t ht=>?_⟩
  exact rb (show (v,(y,t))∈ball z0 r by simpa only [mem_ball,Prod.dist_eq,max_lt_iff,z0] using And.intro vm (And.intro hy ht))

end EAC.ResultI.StrictCone.Ordinary16
end
