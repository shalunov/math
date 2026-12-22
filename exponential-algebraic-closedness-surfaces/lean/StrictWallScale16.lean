module
public import StrictResolvedWalls16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Newton Kummer EAC.ResultI.Toric16.Cauchy
variable {d:ℕ} {J:Type} [Fintype J]

theorem scale_walls (g:J→Vec d→ℂ) (ag:∀j,AnalyticAt ℂ (g j) 0)
    (w:∀i j,i≠j→IsMonomial (fun x=>g i x-g j x)):
    ∃r:ℝ,0<r ∧ ∃a:J→J→Fin d→ℕ,
      (∀j,∀z∈cube d,AnalyticAt ℂ (fun x=>g j ((r:ℂ) • x)) z) ∧
      ∀j k,j≠k→∀z∈cube d,NamedAt z (a j k) (fun x=>g j ((r:ℂ) • x)-g k ((r:ℂ) • x)):=by
  classical
  let E:={q:J×J//q.1≠q.2}
  choose e u au nu id using fun q:E=>w q.val.1 q.val.2 q.property
  have near:∀ᶠ z in 𝓝 (0:Vec d),(∀j,AnalyticAt ℂ (g j) z) ∧
      ∀q:E,AnalyticAt ℂ (u q) z ∧ u q z≠0 ∧ (fun x=>g q.val.1 x-g q.val.2 x)=ᶠ[𝓝 z]fun x=>monom (e q) x*u q x:=
    (eventually_all.mpr (fun i=>(ag i).eventually_analyticAt)).and (eventually_all.mpr (fun q=>
      (au q).eventually_analyticAt.and (((au q).continuousAt.eventually_ne (nu q)).and (id q).eventually_nhds)))
  obtain ⟨s,sp,ball⟩:=Metric.mem_nhds_iff.mp near
  let r:=s/2
  have rp:0<r:=by unfold r;positivity
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have into (z) (hz:z∈cube d): (r:ℂ) • z∈Metric.ball (0:Vec d) s:=by
    rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    have h:‖z‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).mpr hz
    have :=mul_le_mul_of_nonneg_left h rp.le;dsimp [r] at *;linarith
  let a (j k:J):Fin d→ℕ:=if h:j≠k then e ⟨(j,k),h⟩ else 0
  refine ⟨r,rp,a,fun j z hz=>((ball (into z hz)).1 j).comp (scale_an _ _),?_⟩
  intro j k ne z sz;let q:E:=⟨(j,k),ne⟩
  obtain ⟨hol,nz,rep⟩:=(ball (into z sz)).2 q
  let c:=monom (e q) (fun _=>(r:ℂ))
  have cn:c≠0:=monom_live _ (fun _=>rn)
  refine ⟨fun t=>c*u q ((r:ℂ) • t),analyticAt_const.mul (hol.comp (scale_an _ _)),mul_ne_zero cn nz,?_⟩
  filter_upwards [(scale_an (r:ℂ) z).continuousAt.tendsto.eventually rep] with t eq
  change g j ((r:ℂ) • t)-g k ((r:ℂ) • t)=_
  rw [show g j ((r:ℂ) • t)-g k ((r:ℂ) • t)=_ from eq,scalar_prefix,show a j k=e q from dif_pos ne]
  unfold c;ring

theorem power_lift {I:Type*} {F:Filter I} (s:ℝ) (sp:0<s) (m:ℕ) (mp:0<m) (x:I→Vec d)
    (hx:Tendsto x F (𝓝 0)):
    ∃v:I→Vec d,Tendsto v F (𝓝 0) ∧ ∀i,adjusted s m (v i)=x i:=by
  choose v h using fun i j=>IsAlgClosed.exists_pow_nat_eq ((x i j)/(s:ℂ)) (n:=m) mp
  have sn:(s:ℂ)≠0:=Complex.ofReal_ne_zero.mpr sp.ne'
  refine ⟨v,tendsto_pi_nhds.mpr ?_,fun i=>funext (fun j=>?_ )⟩
  · intro j;apply Metric.tendsto_nhds.mpr;intro ε pos
    have ee:0<ε^m:=pow_pos pos _
    have limit:Tendsto (fun i=>x i j/(s:ℂ)) F (𝓝 0):=by simpa using ((tendsto_pi_nhds.mp hx j).div_const (s:ℂ))
    filter_upwards [Metric.tendsto_nhds.mp limit _ ee] with i near
    change dist (v i j) 0<ε;rw [dist_zero_right];apply lt_of_pow_lt_pow_left₀ _ pos.le
    simpa only [dist_zero_right,←h i j,norm_pow] using near
  change (s:ℂ)*(v i j)^m=x i j;rw [h];field_simp

end EAC.ResultI.Toric16.Blow
end
