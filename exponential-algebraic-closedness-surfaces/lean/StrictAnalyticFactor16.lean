module
public import StrictAnalyticDivision16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Cauchy
open Newton
variable {d:ℕ}

theorem germ_domain {f g:Vec d→ℂ} (af:AnalyticAt ℂ f 0) (ag:AnalyticAt ℂ g 0)
    (eq:∀ᶠ t in 𝓝 0,f t*g t=0) : f=ᶠ[𝓝 0]0 ∨ g=ᶠ[𝓝 0]0 := by
  obtain ⟨r,rp,cover⟩:=Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and (ag.eventually_analyticAt.and eq))
  by_cases all:∀x∈ball (0:Vec d) r,f x=0
  · exact Or.inl (Filter.eventually_of_mem (ball_mem_nhds _ rp) all)
  push Not at all;obtain ⟨v,hv,nv⟩:=all
  have near:g=ᶠ[𝓝 v]0:=by
    filter_upwards [isOpen_ball.mem_nhds hv,(cover hv).1.continuousAt.eventually_ne nv] with z hz nz
    exact (mul_eq_zero.mp (cover hz).2.2).resolve_left nz
  have full:EqOn g 0 (ball 0 r):=(show AnalyticOnNhd ℂ g (ball 0 r) from fun _ h=>(cover h).2.1).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball _ _).isPreconnected hv near
  exact Or.inr (Filter.eventually_of_mem (ball_mem_nhds _ rp) fun _ h=>full h)

def collapse (j:Fin d) (z:Vec d):Vec d:=Function.update z j 0
theorem collapse_an (j:Fin d) (z:Vec d):AnalyticAt ℂ (collapse j) z:=by
  apply analyticAt_pi_iff.mpr;intro i;by_cases h:i=j
  · subst i;simpa only [collapse,Function.update_self] using (show AnalyticAt ℂ (fun _:Vec d=>(0:ℂ)) z from analyticAt_const)
  simpa only [collapse,Function.update_of_ne h,id_eq] using (analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec d→Vec d) z from analyticAt_id) i)
theorem collapse_eq {z:Vec d} {j:Fin d} (hz:z j=0):collapse j z=z:=by
  unfold collapse;rw [←hz];exact Function.update_eq_self ..
theorem axis_prime {f g:Vec d→ℂ} (af:AnalyticAt ℂ f 0) (ag:AnalyticAt ℂ g 0) (j:Fin d)
    (eq:∀ᶠ x in 𝓝 0,x j=0→f x*g x=0):
    (∀ᶠ x in 𝓝 (0:Vec d),x j=0→f x=0) ∨ (∀ᶠ x in 𝓝 (0:Vec d),x j=0→g x=0) := by
  have e:collapse j 0=0:=collapse_eq rfl
  have tend:Tendsto (collapse j) (𝓝 0) (𝓝 0):=by simpa only [e] using (collapse_an j 0).continuousAt.tendsto
  have a:AnalyticAt ℂ (f ∘ collapse j) 0:=(e.symm ▸ af).comp (collapse_an j 0)
  have b:AnalyticAt ℂ (g ∘ collapse j) 0:=(e.symm ▸ ag).comp (collapse_an j 0)
  obtain h|h:=germ_domain a b ((tend.eventually eq).mono (fun x hx=>hx (by simp [collapse])))
  · left;filter_upwards [h] with z hz t;simpa only [Function.comp_apply,collapse_eq t,Pi.zero_apply] using hz
  right;filter_upwards [h] with z hz t;simpa only [Function.comp_apply,collapse_eq t,Pi.zero_apply] using hz

def inc (e:Fin d→ℕ) (j:Fin d) (i:Fin d):=e i+if i=j then 1 else 0
theorem inc_sum (e:Fin d→ℕ) (j:Fin d):∑i,inc e j i=(∑i,e i)+1:=by simp [inc,Finset.sum_add_distrib]
theorem inc_val (e:Fin d→ℕ) (j:Fin d) (z:Vec d):monom (inc e j) z=monom e z*z j:=by
  unfold monom;simp only [inc,pow_add,Finset.prod_mul_distrib];congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ ne;simp [ne]
  simp

def IsMonomial (f:Vec d→ℂ):Prop:=∃a:Fin d→ℕ,∃u:Vec d→ℂ,AnalyticAt ℂ u 0 ∧ u 0≠0 ∧ f=ᶠ[𝓝 0]fun z=>monom a z*u z

/-- Every analytic factor of a coordinate monomial is a coordinate monomial
times an analytic unit. Uses neither local factoriality nor resolution. -/
theorem factors (e:Fin d→ℕ) {f g:Vec d→ℂ} (af:AnalyticAt ℂ f 0) (ag:AnalyticAt ℂ g 0)
    (prod:∀ᶠ z in 𝓝 0,f z*g z=monom e z):IsMonomial f ∧ IsMonomial g := by
  classical
  by_cases zero:e=0
  · have nz:f 0*g 0=1:=by simpa [zero,monom] using prod.self_of_nhds
    have ne:=nz.trans_ne one_ne_zero
    exact ⟨⟨0,f,af,left_ne_zero_of_mul ne,Eventually.of_forall (fun _=>by simp [monom])⟩,
      ⟨0,g,ag,right_ne_zero_of_mul ne,Eventually.of_forall (fun _=>by simp [monom])⟩⟩
  obtain ⟨j,hj⟩:=Function.ne_iff.mp zero
  change e j≠0 at hj
  let a:=Function.update e j (e j-1)
  have recov:inc a j=e:=by
    funext i;by_cases h:i=j
    · subst i;simp [inc,a, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)]
    simp [inc,a,h,Function.update_of_ne]
  have dec:(∑i,a i)<∑i,e i:=by rw [←recov,inc_sum];omega
  have test:∀ᶠ z in 𝓝 0,z j=0→f z*g z=0:=by
    filter_upwards [prod] with z hz h;rw [hz,←recov,inc_val,h,mul_zero]
  have aj:AnalyticAt ℂ (fun z:Vec d=>z j) 0:=analyticAt_pi_iff.mp analyticAt_id j
  have next {F G:Vec d→ℂ} (aF:AnalyticAt ℂ F 0) (aG:AnalyticAt ℂ G 0)
      (pr:∀ᶠ z in 𝓝 0,F z*G z=monom e z) (van:∀ᶠ z in 𝓝 (0:Vec d),z j=0→F z=0):
      IsMonomial F ∧ IsMonomial G := by
    obtain ⟨h,ah,divide⟩:=divide_axis aF j van
    have eq:(fun z=>h z*G z)=ᶠ[𝓝 0]monom a:=by
      apply torus_uniqueness (ah.mul aG) (monom_analytic a 0)
      filter_upwards [pr,divide] with z p q nz
      rw [q,←recov,inc_val] at p
      apply mul_right_cancel₀ (nz j);change h z*G z*z j=_
      calc
        _ = z j*h z*G z := by ring
        _ = _ := p
    obtain ⟨⟨b,u,au,nu,id⟩,gv⟩:=factors a ah aG eq
    refine ⟨⟨inc b j,u,au,nu,?_⟩,gv⟩
    filter_upwards [divide,id] with z p q
    change F z=monom (inc b j) z*u z
    rw [p,q,inc_val];ring
  obtain h|h:=axis_prime af ag j test
  · exact next af ag prod h
  exact (next ag af (prod.mono fun z hz=>(mul_comm _ _).trans hz) h).symm
termination_by ∑i,e i

end EAC.ResultI.Toric16.Cauchy
end
