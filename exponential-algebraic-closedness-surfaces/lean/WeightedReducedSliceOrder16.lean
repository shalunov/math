module
public import WeightedReducedCoarea16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
def readProjection (e:Plane≃L[ℂ]Plane):Plane→L[ℂ]ℂ:=(ContinuousLinearMap.fst ℂ ℂ ℂ).comp e.symm.toContinuousLinearMap
theorem coordinates_kill (e:Plane≃L[ℂ]Plane)(L:Plane→L[ℂ]ℂ){v:Plane}(nv:readProjection e v≠0)(kv:L v=0)(nn:L≠0):L (e (0,1))≠0:=by
  intro kz;let h:=L.comp e.toContinuousLinearMap
  have val(x:Plane):h x=x.1 * h (1,0)+x.2 * h (0,1):=by
    calc h x=h (x.1 • (1,0)+x.2 • (0,1)):=by congr 1;ext <;>simp
         _=_:=by rw [map_add,map_smul,map_smul];rfl
  have z:h (0,1)=0:=kz
  have full: h (e.symm v)=0:=by change L (e (e.symm v))=0;simpa using kv
  rw [val,z,mul_zero,add_zero] at full
  have z1:h (1,0)=0:=(mul_eq_zero.mp full).resolve_left nv
  apply nn;apply ContinuousLinearMap.ext;intro x;change L x=0
  have y:=val (e.symm x);rw [z1,z,mul_zero,mul_zero,add_zero] at y
  simpa only [h,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using y
theorem fibre_order_one {F:Plane→ℂ}{U:Set Plane}(op:IsOpen U)(af:AnalyticOnNhd ℂ F U)(active:∀p∈U,F p=0→¬F=ᶠ[𝓝 p]0)
    (e:Plane≃L[ℂ]Plane):
    ∀ᵐz:ℂ,∀u:ℂ,e (z,u)∈U→F (e (z,u))=0→fderiv ℂ F (e (z,u))≠0→analyticOrderAt (fun j=>F (e (z,j))) u=1:=by
  obtain ⟨B⟩:=regular_bank op af
  let L:=readProjection e
  let g(i:ℕ):ℂ→ℂ:=L∘(B.C i).φ
  have an(i z)(zm:z∈(B.C i).D):AnalyticAt ℂ (g i) z:=(L.analyticAt _).comp ((B.C i).φa z zm)
  let X(i:ℕ):={u∈(B.C i).D | deriv (g i) u=0}
  have null(i):volume (g i '' X i)=0:=by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (fun u mu=>((an i u mu.1).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    intro u mu;apply abs_eq_zero.mp;rw [normalized_jac (an i u mu.1).differentiableAt,show deriv (g i) u=0 from mu.2];simp
  let Q:={p∈U|F p=0∧¬smoothGerm F p}
  have nq:volume (L '' Q)=0:=((singular_countable af active).image L).measure_zero _
  have bad:volume ((L '' Q) ∪ ⋃i,g i '' X i)=0:=measure_union_null nq (measure_iUnion_null null)
  filter_upwards [show ∀ᵐz:ℂ,z∉((L '' Q)∪⋃i,g i '' X i) from ae_iff.mpr (by simpa only [Classical.not_not,Set.ofPred_mem_eq] using bad)] with z no
  intro u ins hit non
  let p:=e (z,u)
  have lp:L p=z:=by change (e.symm (e _)).1=_;simp
  have sm:smoothGerm F p:=by by_contra n;exact no (Or.inl ⟨p,⟨ins,hit,n⟩,lp⟩)
  have bp:p∈⋃i,B.P i:=by rw [B.total];exact ⟨ins,hit,sm⟩
  obtain ⟨i,m⟩:=mem_iUnion.mp bp
  let C:=B.C i;let x:=C.τ p
  have xd:x∈C.D:=C.lands (B.sub i m)
  have eq:C.φ x=p:=C.back _ (B.sub i m) hit
  have dg:deriv (g i) x≠0:=by
    intro h;apply no;right;apply mem_iUnion.mpr;refine ⟨i,x,⟨xd,h⟩,?_⟩;change L (C.φ x)=z;rw [eq,lp]
  have xl:L (deriv C.φ x)≠0:=((L.hasFDerivAt.comp_hasDerivAt x (C.φa x xd).differentiableAt.hasDerivAt).deriv ▸ dg)
  have derivF:fderiv ℂ F p (deriv C.φ x)=0:=by
    have zero:F∘C.φ=ᶠ[𝓝 x](0:ℂ→ℂ):=Filter.mem_of_superset (C.od.mem_nhds xd) (fun s ms=>(C.reads s ms).1)
    have ic:C.φ x∈U:=eq ▸ ins
    rw [←eq]
    rw [←((af _ ic).differentiableAt.hasFDerivAt.comp_hasDerivAt x ((C.φa x xd).differentiableAt.hasDerivAt)).deriv,zero.deriv_eq];simp
  have nk:=coordinates_kill e _ xl derivF non
  let h:ℂ→Plane:=fun j=>e (z,j)
  have dh:HasDerivAt h (e (0,1)) u:=e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u z).prodMk (hasDerivAt_id u))
  have ah:AnalyticAt ℂ h u:=(e.analyticAt _).comp (analyticAt_const.prod analyticAt_id)
  exact ((af p ins).comp (f:=h) ah).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hit (((af p ins).differentiableAt.hasFDerivAt.comp_hasDerivAt u dh).deriv.symm ▸ nk)
end EAC.ResultI.Weighted15.Divisor16
end
