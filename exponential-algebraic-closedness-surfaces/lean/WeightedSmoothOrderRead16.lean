module
public import WeightedBranchIsolation16
public import WeightedGenericPerturb16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
variable {F:(ℂ × ℂ)→ℂ}{b c:ℂ}
/-- Comparison required by charging: a genuine smooth graph chart has
exactly the same test order as the primitive normalized branch, for *any*
actual transverse projection used to normalize. -/
theorem order_on_smooth_graph (A:DiscAtlas F b c)(i:Fin A.size)(γ:ℂ→(ℂ × ℂ))(τ:(ℂ × ℂ)→ℂ)
    (aτ:AnalyticAt ℂ τ (b,c))(graph:∀ᶠp in 𝓝 (b,c),F p=0→γ (τ p)=p)
    (G:(ℂ × ℂ)→ℂ)(hg:AnalyticAt ℂ (G ∘ γ) (τ (b,c))):
    analyticOrderAt (G ∘ A.φ i) 0=analyticOrderAt (G ∘ γ) (τ (b,c)):=by
  let φ:=A.φ i
  let D:=rootDisc A.h (A.e i)
  have inside:(0:ℂ)∈D:=mem_ball_self (Real.exp_pos _)
  have dN:D∈𝓝 (0:ℂ):=isOpen_ball.mem_nhds inside
  have ctr:φ 0=(b,c):=by simp [φ,DiscAtlas.φ,parametrization,zero_pow (A.epos i).ne',A.center]
  have af:=A.analytic_φ i 0 inside
  have limit:Tendsto φ (𝓝 (0:ℂ)) (𝓝 (b,c)):=by rw [←ctr];exact af.continuousAt
  let f:=τ ∘ φ
  have fa:AnalyticAt ℂ f 0:=aτ.comp_of_eq af ctr
  have acts:∀ᶠs in 𝓝 (0:ℂ),γ (f s)=φ s:=by
    filter_upwards [limit.eventually graph,dN] with s hs sd;exact hs (A.actual i s sd).2
  let g:=fun s=>f s-f 0
  have ga:AnalyticAt ℂ g 0:=fa.sub analyticAt_const
  have gn:analyticOrderAt g 0≠⊤:=by
    intro top_
    have ev:=analyticOrderAt_eq_top.mp top_
    have e0:=acts.self_of_nhds
    obtain ⟨u,⟨uf,uv⟩,un⟩:=((ev.and acts).filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))).and self_mem_nhdsWithin |>.exists
    change f u-f 0=0 at uf
    have dup:φ u=φ 0:=uv.symm.trans ((congrArg γ (sub_eq_zero.mp uf)).trans e0)
    have fe:=congrArg Prod.fst dup
    change b+u^(A.e i)=b+(0:ℂ)^(A.e i) at fe
    exact pow_ne_zero (A.e i) (show u≠0 from un) ((add_left_cancel fe).trans (zero_pow (A.epos i).ne'))
  obtain ⟨m,mo⟩:=ENat.ne_top_iff_exists.mp gn
  have order:analyticOrderAt g 0=(m:ℕ∞):=mo.symm
  have mp:0<m:=by
    by_contra! n;obtain rfl:m=0:=by omega
    have zero:=ga.analyticOrderAt_eq_zero.mp (by simpa using order)
    exact zero (sub_self _)
  have ne:∀ᶠu in 𝓝 (0:ℂ),u∈D ∧ γ (f u)=φ u:=by filter_upwards [dN,acts] with u hu h;exact ⟨hu,h⟩
  obtain ⟨U,sub,uo,u0⟩:=_root_.mem_nhds_iff.mp ne
  obtain ⟨z,⟨j,slots⟩,zn⟩:=((split_zero ga mp order (uo.mem_nhds u0)).and self_mem_nhdsWithin).exists
  have jj:Subsingleton (Fin m):=⟨fun k l=>by
    have v:=sub (slots k).1;have w:=sub (slots l).1
    have fk:f (j k)=f (j l):=sub_left_inj.mp ((slots k).2.1.trans (slots l).2.1.symm)
    have pp:φ (j k)=φ (j l):=v.2.symm.trans ((congrArg γ fk).trans w.2)
    have az(a:Fin m):j a≠0:=by intro e;have e':g (j a)=z:=(slots a).2.1;rw [e] at e';exact zn (by simpa [g] using e'.symm)
    exact j.injective ((A.distinct i i _ _ ⟨v.1,az k⟩ ⟨w.1,az l⟩ pp).2)⟩
  have one:m=1:=by have hs:=Fintype.card_le_one_iff_subsingleton.mpr jj;simp only [Fintype.card_fin] at hs;omega
  have ord1:analyticOrderAt g 0=1:=by simpa [one] using order
  have read:G ∘ φ =ᶠ[𝓝 (0:ℂ)] (G ∘ γ) ∘ f:=acts.mono (fun u e=>congrArg G e.symm)
  have g0:f 0=τ (b,c):=congrArg τ ctr
  have gh0:AnalyticAt ℂ (G ∘ γ) (f 0):=by rw [g0];exact hg
  rw [analyticOrderAt_congr read,gh0.analyticOrderAt_comp fa,ord1,mul_one,g0]
end EAC.ResultI.Weighted15.Divisor16
end
