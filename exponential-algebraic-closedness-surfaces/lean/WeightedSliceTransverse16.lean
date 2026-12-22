module
public import WeightedReducedSliceOrder16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem transverse_slices {F:Plane→ℂ}{U:Set Plane}(op:IsOpen U)(af:AnalyticOnNhd ℂ F U)(active:∀p∈U,F p=0→¬F=ᶠ[𝓝 p]0)
    (e:Plane≃L[ℂ]Plane):
    ∀ᵐz:ℂ,∀u:ℂ,e (z,u)∈U→F (e (z,u))=0→¬(fun j=>F (e (z,j)))=ᶠ[𝓝 u] (0:ℂ→ℂ):=by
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
  intro u ins hit ident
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
  let h:ℂ→Plane:=fun j=>e (z,j)
  have dh:HasDerivAt h (e (0,1)) u:=e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u z).prodMk (hasDerivAt_id u))
  have bt:∀ᶠj in 𝓝 u,h j∈C.O:=dh.continuousAt.eventually (C.oo.mem_nhds (B.sub i m))
  have fx:=bt.and ident
  have cut:(C.φ∘(C.τ∘h))=ᶠ[𝓝 u] h:=fx.mono (fun j h=>C.back _ h.1 h.2)
  have ht:=((C.τa _ (B.sub i m)).differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=h) u dh)
  let a:=fderiv ℂ C.τ p (e (0,1))
  have chain:HasDerivAt (C.φ∘(C.τ∘h)) (a • deriv C.φ x) u:= (C.φa _ xd).differentiableAt.hasDerivAt.scomp u ht
  have der:a • deriv C.φ x=e (0,1):=chain.deriv.symm.trans (cut.deriv_eq.trans dh.deriv)
  have lh:L (e (0,1))=0:=by change (e.symm (e _)).1=_;simp
  have k:a*L (deriv C.φ x)=0:=by rw [←lh,←der,map_smul];rfl
  rw [(mul_eq_zero.mp k).resolve_right xl,zero_smul] at der
  have neq:(e (0,1):Plane)≠0:=e.map_ne_zero_iff.mpr (by simp)
  exact neq der.symm
end EAC.ResultI.Weighted15.Divisor16
end
