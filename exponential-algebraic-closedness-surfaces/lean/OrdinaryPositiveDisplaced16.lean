module
public import OrdinaryPositivePatch16
public import OrdinaryDisplacedBox16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Ordinary16 Toric16.General16 Normal14
variable {d:ℕ} {W:Set (Point (d+2))} {X:Set (Vec (d+2))}
theorem Catalogue.positive_displaced_box {L:Layout W d}(C:Catalogue L)(m:Model W d)(ih:Fin d)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(gd:GoodDirection W X)
    (D:Set (WeightCone (d+2)))(den:Dense D):
    ∃(A:Rows 2 (d+2))(O:Set (Vec 2))(s:Vec 2→Vec (d+2)), Indep A ∧ Dominant X (addMap A) ∧ IsOpen O ∧ BranchOver X A O s ∧
    ∃σ:Code C.walls,∃j∈L.jets,0<C.mass σ j ∧ j.range=(realRows A).ker ∧ ∃c∈patch C.walls σ,j c∈RegularFlat W A ∧
    ∀η:ℝ,0<η→∃v∈D,∃a:WeightCone 2,∃r:ℝ,0<r ∧ ∀y∈ball (imaginaryBase a) r,∀t∈ball (1:ℂ) r,
    t.re≠0 ∧ shiftBase A v y t∈O ∧ chartAt A s v y t≠0 ∧ realVector (displaced A s v y t)∈ball (j c) η ∧
    integralRows A (displaced A s v y t)=y:=by
  obtain ⟨A,hi,dom,reg,b,O,oo,bo,s,br⟩:=good_direction_has_branch hx dim gd
  obtain ⟨σ,j,jf,pos,plane,c,pc,rc⟩:=C.positive_patch m ih A hi reg
  refine ⟨A,O,s,hi,dom,oo,br,σ,j,jf,pos,plane,c,pc,rc,?_⟩
  intro η ep
  have din:Dense (({0}:Set (WeightCone 2))ᶜ):=by simpa using (dense_compl_space (⊥:Submodule ℝ (WeightCone 2)) bot_ne_top)
  obtain ⟨a,ao,an⟩:=din.inter_open_nonempty (imaginaryBase ⁻¹' O) (oo.preimage continuous_imaginaryBase) ⟨b,bo⟩
  have nz:imaginaryBase a≠0:=by
    intro h;apply an;apply funext;intro i
    have:=congrArg Complex.im (congrFun h i);simpa [imaginaryBase] using this
  let q:=s (imaginaryBase a)
  have qr:integralRows A q=imaginaryBase a:=(integralRows_apply ..).trans (br _ ao).2.2.1
  have qn:q≠0:=by intro z;exact nz (qr.symm.trans (z ▸ map_zero _))
  let w:=j c
  let v0:=w-realVector q
  let z0:WeightCone (d+2) × (Vec 2 × ℂ):=(v0,imaginaryBase a,1)
  let B:=fun z:WeightCone (d+2) × (Vec 2 × ℂ)=>shiftBase A z.1 z.2.1 z.2.2
  have rw0:realRows A w=0:=by change j c∈(realRows A).ker;rw [←plane];exact ⟨c,rfl⟩
  have vr:realRows A v0=0:=by dsimp only [v0];rw [map_sub,rw0,rows_re,qr];ext i;simp [realVector,imaginaryBase]
  have vb:integralRows A (liftWeight v0)=0:=by rw [rows_lift,vr];rfl
  have b0:B z0=imaginaryBase a:=by change _-(1:ℂ)•integralRows A (liftWeight v0)=_;rw [vb,smul_zero,sub_zero]
  have bmem:B z0∈O:=by rw [b0];exact ao
  have ct:Continuous (liftWeight (n:=d+2)):=by unfold liftWeight;fun_prop
  have cb:Continuous B:= (continuous_fst.comp continuous_snd).sub ((continuous_snd.comp continuous_snd).smul ((integralRows A).continuous_of_finiteDimensional.comp (ct.comp continuous_fst)))
  have localB:∀ᶠz in 𝓝 z0,B z∈O:=cb.continuousAt.eventually (oo.mem_nhds bmem)
  have cs:ContinuousAt (s∘B) z0:=((br _ bmem).1.continuousAt).comp cb.continuousAt
  let G:=fun z:WeightCone (d+2) × (Vec 2 × ℂ)=>displaced A s z.1 z.2.1 z.2.2
  have cg:ContinuousAt G z0:=by
    have ct:Continuous (liftWeight (n:=d+2)):=by unfold liftWeight;fun_prop
    exact cs.add (((continuous_snd.comp continuous_snd).smul (ct.comp continuous_fst)).continuousAt)
  have g0:realVector (G z0)=w:=by
    change realVector ((s (B z0))+(1:ℂ)•liftWeight v0)=_
    rw [b0,one_smul];ext i;simp [realVector,liftWeight,v0,q]
  have cr:Continuous (realVector (n:=d+2)):=by unfold realVector;fun_prop
  have tg:Tendsto (realVector∘G) (𝓝 z0) (𝓝 w):=by
    have h:ContinuousAt (realVector∘G) z0:=cr.continuousAt.comp cg
    simpa only [Function.comp_apply,g0] using h.tendsto
  have event:∀ᶠz in 𝓝 z0, z.2.2.re≠0 ∧ B z∈O ∧ s (B z)≠0 ∧ realVector (G z)∈ball w η:=by
    have t:Continuous (fun z:WeightCone (d+2) × (Vec 2 × ℂ)=>z.2.2.re):=Complex.continuous_re.comp (continuous_snd.comp continuous_snd)
    have sn:(s∘B) z0≠0:=by simpa only [Function.comp_apply,b0] using qn
    exact ((t.continuousAt.eventually_ne (show z0.2.2.re≠0 from one_ne_zero)).and (localB.and ((cs.eventually_ne sn).and (tg.eventually (ball_mem_nhds _ ep)))))
  obtain ⟨r,rp,rb⟩:=Metric.mem_nhds_iff.mp event
  obtain ⟨v,vm,vd⟩:=den.inter_open_nonempty (ball v0 r) isOpen_ball ⟨v0,mem_ball_self rp⟩
  refine ⟨v,vd,a,r,rp,fun y hy t ht=>?_⟩
  have ⟨tn,bh,nh,rh⟩:=rb (show (v,(y,t))∈ball z0 r by simpa only [mem_ball,Prod.dist_eq,max_lt_iff,z0] using And.intro vm (And.intro hy ht))
  exact ⟨tn,bh,nh,rh,displaced_right br bh⟩
end EAC.ResultI.StrictCone.Newton16
end
