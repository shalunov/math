module
public import ECCountPhaseSlices16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14

/-- The critical angular values of a square holomorphic map have zero
angular measure on EVERY prescribed real slice, including exceptional
real slices of ambient-null subsets. The conclusion is not just ordinary
ambient Sard, and does not move the modulus. -/
theorem critical_angles_null (d:ℕ)(f:Vec d→Vec d)(r:Space d):volume (criticalSlice f r)=0:=by
  classical
  induction d with
  | zero=>
    have no:criticalSlice f r=∅:=eq_empty_iff_forall_notMem.mpr (fun b ⟨_,_,_,_,bad⟩=>bad (fun _ _ _=>Subsingleton.elim _ _))
    simp [no]
  | succ d IH=>
    let f₀(z:Vec (d+1)):=f z 0
    let ft(z:Vec (d+1)):=Fin.tail (f z)
    obtain ⟨A,cntA,small⟩:=critical_zero_atlas f₀
    let _:Countable A:=cntA.toEncodable.countable
    have avoidA(a:A):∀ᵐt:ℝ,∀ᵐw:Space d,Fin.cons t w∉angleSlice (f∘a.val) r:=(pure_sections_iff _ (angleSlice_measurable ..)).mp
      (lower_null (Nat.lt_succ_self d) _ _)
    let bad:=Complex.im '' {c:ℂ|∃z:Vec (d+1),f₀=ᶠ[𝓝 z] fun _=>c}
    have no:∀ᵐt:ℝ,t∉bad:=by apply ae_iff.mpr;simpa using ((countable_constant_values f₀).image Complex.im).measure_zero volume
    apply (pure_sections_iff _ (critical_measurable ..)).mpr
    filter_upwards [ae_all_iff.mpr avoidA,no] with t outer constant
    let c:ℂ:=⟨r 0,t⟩
    let H(z:Vec (d+1)):=f₀ z-c
    obtain ⟨B,cntB,cover⟩:=countable_regular_levels H
    let _:Countable B:=cntB.toEncodable.countable
    have avoidB(b:B):∀ᵐw:Space d,w∉criticalSlice (ft∘b.val) (Fin.tail r):=by apply ae_iff.mpr;simpa using IH _ _
    filter_upwards [ae_all_iff.mpr outer,ae_all_iff.mpr avoidB] with w notA notB
    rintro ⟨z,af,real,imag,fail⟩
    have a0:AnalyticAt ℂ f₀ z:=analyticAt_pi_iff.mp af 0
    have ez:f₀ z=c:=Complex.ext (congrFun real 0) (by simpa [c,f₀,imagVec] using congrFun imag 0)
    have nc:¬(f₀=ᶠ[𝓝 z] fun _=>f₀ z):=fun multi=>constant ⟨c,⟨z,ez ▸ multi⟩,rfl⟩
    by_cases nz:fderiv ℂ f₀ z=0
    · obtain ⟨h,hh,u,an,hit⟩:=small z ⟨a0,nz,nc⟩
      apply notA ⟨h,hh⟩
      exact ⟨u,af.comp_of_eq an hit,(congrArg (fun t=>realVector (f t)) hit).trans real,(congrArg (fun t=>imagVec (f t)) hit).trans imag⟩
    have deriv:fderiv ℂ H z=fderiv ℂ f₀ z:=a0.differentiableAt.hasFDerivAt.sub_const c |>.fderiv
    obtain ⟨h,hh,u,au,hu,level⟩:=cover z (a0.sub analyticAt_const) (sub_eq_zero.mpr ez) (deriv ▸ nz)
    rw [deriv] at level
    have af₁:AnalyticAt ℂ ft z:=analyticAt_pi_iff.mpr (fun j=>analyticAt_pi_iff.mp af j.succ)
    apply notB ⟨h,hh⟩
    refine ⟨u,af₁.comp_of_eq au hu,?_,?_,?_⟩
    · change realVector (ft (h u))=Fin.tail r;rw [hu];funext i;exact congrFun real i.succ
    · change imagVec (ft (h u))=w;rw [hu];funext i
      change imagVec (f z) i.succ=w i
      simpa only [Fin.cons_succ] using congrFun imag i.succ
    · apply tail_loses_rank f h u au (hu ▸ af)
      · rw [hu];exact level
      · rw [hu];exact fail
end EAC.ResultI.Phase15
end

