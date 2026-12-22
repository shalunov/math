module
public import StrictWallPreparation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ} {J:Type} [Fintype J]

theorem recenter (p:Vec d) (a:Fin d→ℕ) (f:Vec d→ℂ) (hf:NamedAt p a f):
    IsMonomial (fun t=>f (p+t)):=by
  classical
  obtain ⟨u,au,nu,e⟩:=hf
  let b (i:Fin d):ℕ:=if p i=0 then a i else 0
  let v (i:Fin d) (t:Vec d):ℂ:=if p i=0 then 1 else (p i+t i)^a i
  have av (i):AnalyticAt ℂ (v i) 0:=by
    by_cases h:p i=0
    · simpa [v,h] using (show AnalyticAt ℂ (fun _:Vec d=>(1:ℂ)) 0 from analyticAt_const)
    have coord:AnalyticAt ℂ (fun x:Vec d=>x i) 0:=analyticAt_pi_iff.mp analyticAt_id i
    simpa [v,h] using (analyticAt_const.fun_add coord).fun_pow (a i)
  have nv (i):v i 0≠0:=by simp [v];split_ifs with h;exact one_ne_zero;exact pow_ne_zero _ h
  have split (t:Vec d):monom a (p+t)=monom b t * ∏i,v i t:=by
    rw [monom,monom,←Finset.prod_mul_distrib];apply Finset.prod_congr rfl;intro i _
    by_cases h:p i=0 <;>simp [b,v,h]
  let shift (z:Vec d):=p+z
  have h0:shift 0=p:=add_zero _
  have ash:AnalyticAt ℂ shift 0:=analyticAt_const.add analyticAt_id
  have ac:AnalyticAt ℂ (u∘shift) 0:=AnalyticAt.comp (f:=shift) (h0.symm ▸ au) ash
  refine ⟨b,fun t=>(∏i,v i t)*u (p+t),
    (Finset.analyticAt_fun_prod _ fun i _=>av i).mul ac,?_,?_⟩
  · change (∏i,v i 0)*u (p+0)≠0;rw [add_zero];exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>nv i)) nu
  have tn:Tendsto shift (𝓝 0) (𝓝 p):=by simpa only [h0] using ash.continuousAt.tendsto
  filter_upwards [tn.eventually e] with z eq;rw [eq,split];ring

theorem compact_lift {X Z I:Type*} [TopologicalSpace Z] [Nonempty Z] (F:Ultrafilter I) (v:I→X)
    (f:Z→X) (S:Set Z) (compact:IsCompact S) (h:∀ᶠ i in F,v i∈f '' S):
    ∃p∈S,∃w:I→Z,Tendsto w F (𝓝 p) ∧ (∀ᶠ i in F,w i∈S ∧ f (w i)=v i):=by
  classical
  let w (i:I):=if e:v i∈f '' S then e.choose else Classical.choice (inferInstance:Nonempty Z)
  have on:∀ᶠ i in F,w i∈S ∧ f (w i)=v i:=h.mono fun i e=>by dsimp only [w];rw [dif_pos e];exact e.choose_spec
  obtain ⟨p,mem,lim⟩:=compact.ultrafilter_le_nhds' (F.map w) (show ∀ᶠ i in F,w i∈S from on.mono fun _ h=>h.1)
  exact ⟨p,mem,w,lim,on⟩

theorem clean_shift (T:Recipe (d+1)) (p:Vec (d+1)) (j:J) (g:J→Vec d→ℂ)
    (ag:∀i,∀z∈cube d,AnalyticAt ℂ (g i) z) (inside:p∈region g j T):
    AnalyticAt ℂ (fun t=>patch g j T (p+t)) 0:=by
  have h:=T.inside (region_sub _ _ _ inside)
  let b (t:Vec (d+1)):=Fin.tail (T.map t)
  have ab:AnalyticAt ℂ b p:=analyticAt_pi_iff.mpr fun i=>analyticAt_pi_iff.mp (T.analytic p) i.succ
  have ap:AnalyticAt ℂ (patch g j T) p:=by
    apply analyticAt_pi_iff.mpr;intro k;cases k using Fin.cases with
    | zero=>exact (AnalyticAt.comp (f:=b) (ag j _ (fun i=>h i.succ)) ab).add (analyticAt_pi_iff.mp (T.analytic p) 0)
    | succ k=>exact analyticAt_pi_iff.mp (T.analytic p) k.succ
  have shifted:AnalyticAt ℂ (patch g j T) (p+(0:Vec (d+1))):=by simpa using ap
  exact AnalyticAt.comp (f:=fun t:Vec (d+1)=>p+t) shifted (analyticAt_const.add analyticAt_id)

end EAC.ResultI.Toric16.Blow
end
