module
public import WeightedAmbientBranchMass16
public import Mathlib.Analysis.Complex.OpenMapping
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:PhysPlane→ℂ}{b c:ℂ}
theorem DiscAtlas.smooth_unique (A:DiscAtlas F b c)(γ:ℂ→PhysPlane)(τ:PhysPlane→ℂ)
    (aτ:AnalyticAt ℂ τ (b,c))(graph:∀ᶠq in 𝓝 (b,c),F q=0→γ (τ q)=q):Subsingleton (Fin A.size):=by
  let p:PhysPlane:=(b,c)
  let U(i:Fin A.size):Set ℂ:={z|z∈rootDisc A.h (A.e i) ∧ γ (τ (A.φ i z))=A.φ i z}
  have ctr(i:Fin A.size):A.φ i 0=p:=by simp [DiscAtlas.φ,parametrization,zero_pow (A.epos i).ne',A.center,p]
  have nz(i:Fin A.size){z:ℂ}(neq:z≠0):A.φ i z≠p:=by
    intro hit;have bad:=congrArg Prod.fst hit
    change b+z^(A.e i)=b at bad
    exact pow_ne_zero _ neq (add_eq_left.mp bad)
  have member(i:Fin A.size):U i∈𝓝 (0:ℂ):=by
    have sz:0∈rootDisc A.h (A.e i):=mem_ball_self (Real.exp_pos _)
    have ct:Tendsto (A.φ i) (𝓝 0) (𝓝 p):=by rw [←ctr i];exact (A.analytic_φ i 0 sz).continuousAt
    filter_upwards [ct.eventually graph,(isOpen_ball.mem_nhds sz : rootDisc A.h (A.e i)∈𝓝 0)] with z g d
    exact ⟨d,g (A.actual i z d).2⟩
  let k(i:Fin A.size):ℂ→ℂ:=τ ∘ A.φ i
  have k0(i:Fin A.size):k i 0=τ p:=congrArg τ (ctr i)
  have covers(i:Fin A.size):(k i '' U i)∈𝓝 (τ p):=by
    have ac:AnalyticAt ℂ (k i) 0:=aτ.comp_of_eq (A.analytic_φ i 0 (mem_ball_self (Real.exp_pos _))) (ctr i)
    rcases ac.eventually_constant_or_nhds_le_map_nhds with e|open_
    · obtain ⟨z,⟨zz,zm⟩,zn⟩:=(((e.and (member i)).filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))).and self_mem_nhdsWithin).exists
      have C:=congrArg γ zz
      have q0:γ (k i 0)=p:=(mem_of_mem_nhds (member i)).2.trans (ctr i)
      exact (nz i (show z≠0 from zn) (zm.2.symm.trans (C.trans q0))).elim
    · rw [←k0 i];exact open_ (image_mem_map (member i))
  constructor;intro i j
  have both:∀ᶠs in 𝓝 (τ p),s∈k i '' U i ∧ s∈k j '' U j:=inter_mem (covers i) (covers j)
  obtain ⟨s,⟨⟨x,xm,xe⟩,⟨y,ym,ye⟩⟩,sn⟩:=((both.filter_mono (nhdsWithin_le_nhds (s:=({τ p}:Set ℂ)ᶜ))).and self_mem_nhdsWithin).exists
  have nn(i:Fin A.size)(u:ℂ)(e:k i u=s):u≠0:=by rintro rfl;exact sn (e.symm.trans (k0 i))
  exact (A.distinct i j x y ⟨xm.1,nn i x xe⟩ ⟨ym.1,nn j y ye⟩ (xm.2.symm.trans ((congrArg γ (xe.trans ye.symm)).trans ym.2))).1
theorem PointNormalization.smooth_mass_eq {F:PhysPlane→ℂ}{p:PhysPlane}(A:PointNormalization F p)(γ:ℂ→PhysPlane)(τ:PhysPlane→ℂ)
    (aτ:AnalyticAt ℂ τ p)(graph:∀ᶠu in 𝓝 p,F u=0→γ (τ u)=u)(G:PhysPlane→ℂ)(hg:AnalyticAt ℂ (G∘γ) (τ p)):
    A.mass G=(analyticOrderAt (G∘γ) (τ p)).toNat:=by
  let e:=framedHomeo p A.dir A.nonzero
  have ctr:e (0,0)=p:=by change lineFrame p A.dir (0,0)=p;simp [lineFrame]
  have ae:AnalyticAt ℂ e (0,0):=lineFrame_analytic ..
  have tend:Tendsto e (𝓝 (0,0)) (𝓝 p):=by rw [←ctr];exact ae.continuousAt
  let τ':=τ ∘ e
  let γ':=e.symm ∘ γ
  have te:τ' (0,0)=τ p:=congrArg τ ctr
  have T:AnalyticAt ℂ τ' (0,0):=aτ.comp_of_eq ae ctr
  have glob:∀ᶠu in 𝓝 (0,0),(F∘e) u=0→γ' (τ' u)=u:=by
    filter_upwards [tend.eventually graph] with u g van;change e.symm (γ (τ (e u)))=u
    rw [g van,e.symm_apply_apply]
  have gc:(G∘e)∘γ'=G∘γ:=by funext s;change G (e (e.symm (γ s)))=_;rw [e.apply_symm_apply];rfl
  letI:=A.atlas.smooth_unique γ' τ' T glob
  let i:Fin A.atlas.size:=⟨0,A.atlas.nonempty⟩
  have ex:=order_on_smooth_graph A.atlas i γ' τ' T glob (G∘e) (by rw [gc,te];exact hg)
  rw [gc,te] at ex
  change ∑j,(analyticOrderAt (G∘A.branch j) 0).toNat=_
  rw [Finset.sum_eq_single i (fun j _ jne=>(jne (Subsingleton.elim j i)).elim) (by simp)]
  exact congrArg ENat.toNat ex
end EAC.ResultI.Weighted15.Divisor16
end
