module
public import StrictRootBanks16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Kummer Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ}

def pack (b:Vec d→Vec d) (t:Vec (d+1)):Vec (d+1):=Fin.cons (t 0) (b (Fin.tail t))
theorem pack_tail (b:Vec d→Vec d) (t:Vec (d+1)):Fin.tail (pack b t)=b (Fin.tail t):=rfl
theorem pack_an {b:Vec d→Vec d} {t:Vec (d+1)} (ab:AnalyticAt ℂ b (Fin.tail t)):AnalyticAt ℂ (pack b) t:=by
  apply analyticAt_pi_iff.mpr;intro i;cases i using Fin.cases with
  | zero=>exact analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec (d+1)→_) t from analyticAt_id) 0
  | succ i=>exact analyticAt_pi_iff.mp (AnalyticAt.comp (f:=Fin.tail) ab (tail_an t)) i
def mono_lift {d:ℕ} (I:Type*) (F:Ultrafilter I) (x:I→Vec (d+1)) (c:ℂ) (f:Vec (d+1)→ℂ):Prop:=
  ∃h:Vec (d+1)→Vec (d+1),h 0=centre c ∧ AnalyticAt ℂ h 0 ∧ IsMonomial (f∘h) ∧
    (∀a:Fin d→ℕ,IsMonomial (fun t=>monom a (Fin.tail (h t)))) ∧
    ∃v:I→Vec (d+1),Tendsto v F (𝓝 0) ∧ (h∘v)=ᶠ[F]x

theorem mon_unit {f:Vec d→ℂ} (an:AnalyticAt ℂ f 0) (nz:f 0≠0):IsMonomial f:=
  ⟨0,f,an,nz,Eventually.of_forall fun _=>by simp [monom]⟩

theorem cylindrical_lift {I:Type*} (F:Ultrafilter I) (x:I→Vec (d+1)) (c:ℂ) (xc:Tendsto x F (𝓝 (centre c)))
    (P:Eqn d) (b:Vec d→Vec d) (ab:AnalyticAt ℂ b 0) (s:ℝ) (sp:0<s) (m:ℕ) (mp:0<m)
    (g:Fin P.natDegree→Vec d→ℂ) (ag:∀j,AnalyticAt ℂ (g j) 0)
    (factor:∀ᶠ t in 𝓝 (0:Vec d),∀y,height P (b (adjusted s m t),y)=∏j,(y-g j t))
    (gaps:∀i j,i≠j→IsMonomial (fun t=>g i t-g j t)):
    mono_lift I F x c (fun t=>height P (b (Fin.tail t),t 0)):=by
  let funP (t:Vec (d+1)):=height P (b (Fin.tail t),t 0)
  let p:=centre (d:=d) c
  have tc:Fin.tail p=0:=rfl
  by_cases non:funP p≠0
  · let h (t:Vec (d+1)):=p+t
    have h0:h 0=p:=add_zero _
    have an:AnalyticAt ℂ h 0:=analyticAt_const.add analyticAt_id
    have pA:AnalyticAt ℂ funP p:=(analytic_height P _).comp ((AnalyticAt.comp (f:=Fin.tail) (tc.symm ▸ ab) (tail_an p)).prod
      (analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec (d+1)→_) p from analyticAt_id) 0))
    refine ⟨h,h0,an,mon_unit (AnalyticAt.comp (f:=h) (h0.symm ▸ pA) an) (by change funP (h 0)≠0;rw [h0];exact non),?_,fun i=>x i-p,?_,?_⟩
    · intro a;exact ⟨tailRow a,fun _=>1,analyticAt_const,one_ne_zero,Eventually.of_forall (fun t=>by
        change monom a (Fin.tail (p+t))=monom (tailRow a) t*1;rw [tail_monom,mul_one];congr 1;funext i;change 0+t i.succ=_;simp [Fin.tail])⟩
    · simpa [p] using xc.sub_const p
    exact Eventually.of_forall (by intro i;change p+(x i-p)=x i;abel)
  push Not at non
  have f0:=factor.self_of_nhds c
  rw [adjusted_zero s mp] at f0
  have zer:(∏j,(c-g j 0))=0:=f0.symm.trans non
  obtain ⟨j,_,sj⟩:=Finset.prod_eq_zero_iff.mp zer
  haveI:Nonempty (Fin P.natDegree):=⟨j⟩
  have t0:Tendsto (fun i=>Fin.tail (x i)) F (𝓝 (0:Vec d)):=by
    rw [←tc];exact (tail_an p).continuousAt.tendsto.comp xc
  obtain ⟨w,tw,eqw⟩:=power_lift s sp m mp _ t0
  let y (i:I):Vec (d+1):=Fin.cons (x i 0) (w i)
  have lim:Tendsto y F (𝓝 p):=tendsto_pi_nhds.mpr (fun k=>Fin.cases (tendsto_pi_nhds.mp xc 0) (fun l=>tendsto_pi_nhds.mp tw l) k)
  obtain ⟨h,h0,ah,marks,old,v,tv,e⟩:=germ_bank F y c lim g ag gaps ⟨j,(sub_eq_zero.mp sj).symm⟩
  let H:=pack (adjusted s m)∘h
  have pp:pack (adjusted s m) p=p:=by funext i;cases i using Fin.cases with | zero=>rfl | succ i=>exact congrFun (adjusted_zero (d:=d) s mp) i
  have H0:H 0=p:=(congrArg (pack (adjusted s m)) h0).trans pp
  have th:Tendsto (fun t=>Fin.tail (h t)) (𝓝 0) (𝓝 (0:Vec d)):=by rw [←tc,←show h 0=p from h0];exact (tail_an _).continuousAt.tendsto.comp ah.continuousAt.tendsto
  refine ⟨H,H0,(pack_an (adjusted_an s m _)).comp ah,?_,?_,v,tv,?_⟩
  · apply mon_congr _ (mon_prod (fun j=>wall g j∘h) marks)
    filter_upwards [th.eventually factor] with t fact
    exact fact (h t 0)
  · intro a;let k:=monom a (fun _=>(s:ℂ))
    have kn:k≠0:=monom_live _ (fun _=>Complex.ofReal_ne_zero.mpr sp.ne')
    apply mon_congr _ (mon_mul (mon_const kn) (old (fun j=>m*a j)))
    apply Eventually.of_forall;intro t
    change monom a ((s:ℂ) • powers m (Fin.tail (h t)))=_
    rw [scalar_prefix,powers_monom]
  filter_upwards [e] with i eq
  change h (v i)=y i at eq;change pack (adjusted s m) (h (v i))=x i;rw [eq]
  funext k;exact Fin.cases rfl (fun l=>congrFun (eqw i) l) k

end EAC.ResultI.Toric16.Blow
end
