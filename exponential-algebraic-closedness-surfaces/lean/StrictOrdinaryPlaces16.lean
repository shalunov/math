module
public import StrictOrdinaryClock16
public import StrictOrdinaryBlockRank16
public import StrictAnalyticImplicit14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Weighted15
variable {d:ℕ}
theorem straighten_clock (h:ℂ×Vec d→ℂ) (b:Vec d) (an:AnalyticAt ℂ h (0,b))
    (nz:h (0,b)≠0) (m:ℕ) (mp:0<m):
    ∃c:Vec (d+1)→ℂ,AnalyticAt ℂ c (boundaryInclusion d b) ∧
      (∀z,z 0=0→c z=0) ∧
      ∀ᶠz in 𝓝 (boundaryInclusion d b), c z^m*h (c z,Fin.tail z)=z 0^m:=by
  let p:=boundaryInclusion d b
  have pt:Fin.tail p=b:=funext (boundaryInclusion_tail b)
  have p0:p 0=0:=boundaryInclusion_head b
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq (h (0,b))⁻¹ mp
  have rn:r≠0:=by rintro rfl;rw [zero_pow mp.ne'] at hr;exact (inv_ne_zero nz) hr.symm
  let w (v:Vec (d+1) × ℂ):ℂ×Vec d:=(v.1 0*v.2,Fin.tail v.1)
  have w0:w (p,r)=(0,b):=by simp [w,p0,pt]
  have ev (j:Fin (d+1)):AnalyticAt ℂ (fun u:Vec (d+1) × ℂ=>u.1 j) (p,r):=
    ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) j).analyticAt _).comp analyticAt_fst
  have aw:AnalyticAt ℂ w (p,r):=( (ev 0).mul analyticAt_snd).prod (AnalyticAt.pi (fun j:Fin d=>ev j.succ))
  let F (v:Vec (d+1) × ℂ):ℂ:=v.2^m*h (w v)-1
  have af:AnalyticAt ℂ F (p,r):=((analyticAt_snd.pow m).mul ((w0.symm ▸ an).comp aw)).sub analyticAt_const
  have f0:F (p,r)=0:=by simp [F,w0,hr,nz]
  have der:HasDerivAt (fun t=>F (p,t)) ((m:ℂ)*r^(m-1)*h (0,b)) r:=by
    convert ((hasDerivAt_pow m r).mul_const (h (0,b))).sub_const 1 using 1
    ext t;simp [F,w,p0,pt]
  have dn:(m:ℂ)*r^(m-1)*h (0,b)≠0:=mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr mp.ne') (pow_ne_zero _ rn)) nz
  obtain ⟨g,ag,_,root,_⟩:=analytic_simple_branch af f0 der dn
  let c (z:Vec (d+1)):=z 0*g z
  refine ⟨c,((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) 0).analyticAt _).mul ag,
    fun z hz=>by simp [c,hz],?_⟩
  filter_upwards [root] with z zr
  have z1:g z^m*h (c z,Fin.tail z)=1:=sub_eq_zero.mp zr
  simp only [c,mul_pow,mul_assoc] at z1 ⊢
  rw [z1,mul_one]

/-- Local physical coordinates at every complex place of the good divisor
are the original projected rows and an m-th-root time whose mth power is
the original scale. -/
theorem actual_places {A:Type} [CommRing A] [Algebra ℂ A] (Q:Ideal A) (z:Fin d→A)
    (t g a b:A) (m:ℕ) (mp:0<m) (eq:b*t=a*g^m) (aq:a∉Q) (bq:b∉Q) (et:PhysicalEtaleOpen Q z g)
    [Q.IsPrime]:
    ∃f:A,f∉Q ∧ ∀τ:A→ₐ[ℂ]ℂ,τ f≠0→τ g=0→
      ∃s:Vec (d+1)→A→ℂ,(∀x,AnalyticAt ℂ (fun u=>s u x) (boundaryInclusion d (τ∘z))) ∧
       (∀x,s (boundaryInclusion d (τ∘z)) x=τ x) ∧
        ∀ᶠ u in 𝓝 (boundaryInclusion d (τ∘z)),∃η:A→ₐ[ℂ]ℂ,
          (∀x,η x=s u x) ∧ η t=u 0^m ∧ (∀i,η (z i)=u i.succ) ∧ (u 0=0→η g=0):=by
  obtain ⟨D,Dq,bank⟩:=places_on_window Q z g et
  refine ⟨D*a*b,(inferInstance:Q.IsPrime).mul_notMem ((inferInstance:Q.IsPrime).mul_notMem Dq aq) bq,
    fun τ good zero=>?_⟩
  have nz:τ D*τ a*τ b≠0:=by simpa only [map_mul] using good
  have na:=right_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have nb:=right_ne_zero_of_mul nz
  obtain ⟨u,atτ,au,marks⟩:=bank τ (left_ne_zero_of_mul (left_ne_zero_of_mul nz))
  rw [zero] at atτ au marks
  let p:=boundaryInclusion d (τ∘z)
  let h (y:ℂ×Vec d):=u y a/u y b
  have ah:AnalyticAt ℂ h (0,τ∘z):=(au a).div (au b) ((atτ b).trans_ne nb)
  have hn:h (0,τ∘z)≠0:=div_ne_zero ((atτ a).trans_ne na) ((atτ b).trans_ne nb)
  obtain ⟨c,ac,c0,root⟩:=straighten_clock h (τ∘z) ah hn m mp
  let Φ (v:Vec (d+1)):ℂ×Vec d:=(c v,Fin.tail v)
  have at0:Φ p=(0,τ∘z):=Prod.ext (c0 p (boundaryInclusion_head _)) (funext (boundaryInclusion_tail _))
  have aΦ:AnalyticAt ℂ Φ p:=ac.prod (AnalyticAt.pi fun j:Fin d=>
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) j.succ).analyticAt _)
  refine ⟨fun v=>u (Φ v),fun x=>(at0.symm ▸ au x).comp aΦ,fun x=>(congrArg (fun vv=>u vv x) at0).trans (atτ x),?_⟩
  have ct:Tendsto Φ (𝓝 p) (𝓝 (0,τ∘z)):=at0 ▸ aΦ.continuousAt.tendsto
  filter_upwards [ct.eventually marks,ct.eventually ((au b).continuousAt.eventually_ne ((atτ b).trans_ne nb)),root] with v mk bn power
  obtain ⟨η,eqη,gg,zz⟩:=mk
  refine ⟨η,eqη,?_,zz,fun vz=>gg.trans (c0 _ vz)⟩
  have e:=congrArg η eq
  rw [map_mul,map_mul,map_pow] at e
  simp only [eqη] at e
  have en:=eqη t
  rw [en,←power];dsimp [h]
  have cv:u (Φ v) g=c v:=(eqη g).symm.trans gg
  rw [cv] at e
  change u (Φ v) t=c v^m*(u (Φ v) a/u (Φ v) b)
  field_simp;linear_combination e

end EAC.ResultI.StrictCone.OrdLift16
end
