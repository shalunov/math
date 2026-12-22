module
public import ECCountSliceFubini16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {p k l:ℕ}
/-- The reals of k component functions are fixed before their imaginary
parts are tested; no generic displacement of those k real targets is
used. There may be up to k complex parameters, but the total number
of reported imaginary coordinates strictly exceeds the number of
complex parameters. The remaining real parts are unconstrained. -/
theorem holomorphic_tube_null (p k l:ℕ)(enough:p≤k)(gap:p<k+l)
    (f:Vec p→Vec k)(g:Vec p→Vec l)(r:Space k):
    volume (prescribedImage f g r)=0:=by
  classical
  induction p generalizing k with
  | zero=>
    have sub:prescribedImage f g r⊆{(imagVec (f 0),imagVec (g 0))}:=by
      rintro b ⟨z,_,_,_,rfl⟩;rw [Subsingleton.elim z 0];rfl
    apply measure_mono_null sub
    change (volume.prod volume) _=0
    cases k with
    | succ k=>exact measure_singleton _
    | zero=>
      have pos:l≠0:=by omega
      let _:NeZero l:=⟨pos⟩
      exact measure_singleton _
  | succ p IH=>
    cases k with
    | zero=>omega
    | succ k=>
      let f₀(x:Vec (p+1)):=f x 0
      let ft(x:Vec (p+1)):=Fin.tail (f x)
      let bad:=Complex.im '' {c:ℂ|∃x:Vec (p+1),f₀=ᶠ[𝓝 x] fun _=>c}
      have bn:volume bad=0:=((countable_constant_values f₀).image Complex.im).measure_zero volume
      apply volume_cons_sections _ (prescribed_measurable ..)
      have avoid:∀ᵐt:ℝ,t∉bad:=by apply ae_iff.mpr;simpa using bn
      filter_upwards [avoid] with t good
      let c:ℂ:=⟨r 0,t⟩
      let H(x:Vec (p+1)):=f₀ x-c
      obtain ⟨C,cnt,cv⟩:=analytic_zero_atlas H
      let _:Countable C:=cnt.toEncodable.countable
      have nul(h:C):volume (prescribedImage (ft∘h.val) (g∘h.val) (Fin.tail r))=0:=IH k (by omega) (by omega) _ _ _
      have ae(h:C):∀ᵐw:Space k × Space l,w∉prescribedImage (ft∘h.val) (g∘h.val) (Fin.tail r):=by
        apply ae_iff.mpr;simpa using nul h
      filter_upwards [ae_all_iff.mpr ae] with w clean
      rintro ⟨z,af,ag,re,im⟩
      have a0:AnalyticAt ℂ f₀ z:=analyticAt_pi_iff.mp af 0
      have fz:f₀ z=c:=Complex.ext (congrFun re 0) (by simpa [imagVec,f₀,c] using congrFun (congrArg Prod.fst im) 0)
      have hn:H z=0:=sub_eq_zero.mpr fz
      have live:¬H=ᶠ[𝓝 z] fun _=>0:=by
        intro always;apply good
        exact ⟨c,⟨z,always.mono (fun y hy=>sub_eq_zero.mp hy)⟩,rfl⟩
      obtain ⟨h,hh,u,au,hu⟩:=cv z ⟨a0.sub analyticAt_const,hn,live⟩
      have hft:AnalyticAt ℂ ft z:=analyticAt_pi_iff.mpr (fun j=>analyticAt_pi_iff.mp af j.succ)
      have ef:(ft∘h) u=ft z:=congrArg ft hu
      have eg:(g∘h) u=g z:=congrArg g hu
      apply clean ⟨h,hh⟩
      refine ⟨u,hft.comp_of_eq au hu,ag.comp_of_eq au hu,?_,?_⟩
      · rw [ef];funext i;exact congrFun re i.succ
      · rw [ef,eg];apply Prod.ext
        · funext i; change imagVec (f z) i.succ=w.1 i; simpa only [Fin.cons_succ] using congrFun (congrArg Prod.fst im) i.succ
        · exact congrArg (fun b:Space (k+1) × Space l=>b.2) im
end EAC.ResultI.Phase15
end



