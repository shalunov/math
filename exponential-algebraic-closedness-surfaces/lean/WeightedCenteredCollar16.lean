module
public import WeightedPreparedCover16
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
/-- Finite-projection preparation for a genuine plane-analytic germ.
The vertical fibre need only be nonidentical as a germ; no polynomial
equation, flatness, root labels, reducedness, or unramifiedness is input. -/
theorem centered_collar {F:ℂ × ℂ → ℂ}{b c:ℂ}(an:AnalyticAt ℂ F (b,c))
    (nz:¬ (fun z=>F (b,z)) =ᶠ[𝓝 c] (fun _=>0)):
    ∃r R:ℝ,0<r ∧ r<R ∧ ∃U:Set ℂ,IsOpen U ∧ b∈U ∧
      AnalyticOnNhd ℂ F (U ×ˢ closedBall c R) ∧
      (∀w∈U,∀z∈closedBall c R,z∉ball c r→F (w,z)≠0) ∧
      (∀z∈closedBall c R,F (b,z)=0→z=c):=by
  have af:AnalyticAt ℂ (fun z=>F (b,z)) c:=an.comp (analyticAt_const.prod analyticAt_id)
  have e:=af.eventually_eq_zero_or_eventually_ne_zero.resolve_left nz
  obtain ⟨T,tT,TN⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e
  have localA:∀ᶠz in 𝓝 c,AnalyticAt ℂ F (b,z):=(continuousAt_const.prodMk continuousAt_id).tendsto.eventually an.eventually_analyticAt
  obtain ⟨R,rp,small⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem tT localA)
  let r:=R/2
  have rl:r<R:=by dsimp [r];linarith
  have r0:0<r:=by dsimp [r];positivity
  let K:=closedBall c R \ ball c r
  have kc:IsCompact K:=(isCompact_closedBall c R).diff isOpen_ball
  have normal(z)(hz:z∈closedBall c R):AnalyticAt ℂ F (b,z):=(small hz).2
  have vn(z)(hz:z∈K):F (b,z)≠0:=by
    apply TN;refine ⟨(small hz.1).1,?_⟩
    intro ez;change z=c at ez;exact hz.2 (ez ▸ mem_ball_self r0)
  have vop:IsOpen {p:ℂ × ℂ|AnalyticAt ℂ F p ∧ F p≠0}:=by
    apply isOpen_iff_mem_nhds.mpr;intro p hp
    exact hp.1.eventually_analyticAt.and (hp.1.continuousAt.eventually_ne hp.2)
  obtain ⟨U₁,_,o₁,_,u₁,v₁,inc₁⟩:=generalized_tube_lemma (isCompact_singleton (x:=b)) (isCompact_closedBall c R) (isOpen_analyticAt ℂ F) (by rintro ⟨x,y⟩ ⟨hx,hy⟩;rcases hx with rfl;exact normal y hy)
  obtain ⟨U₂,_,o₂,_,u₂,v₂,inc₂⟩:=generalized_tube_lemma (isCompact_singleton (x:=b)) kc vop (by rintro ⟨x,y⟩ ⟨hx,hy⟩;rcases hx with rfl;exact ⟨normal y hy.1,vn y hy⟩)
  let U:=U₁∩U₂
  have ou:IsOpen U:=o₁.inter o₂
  have bu:b∈U:=⟨u₁ rfl,u₂ rfl⟩
  have aa:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R):=fun p hp=>inc₁ ⟨hp.1.1,v₁ hp.2⟩
  have gap:∀w∈U,∀z∈closedBall c R,z∉ball c r→F (w,z)≠0:=fun w hw z hz out=>(inc₂ ⟨hw.2,v₂ ⟨hz,out⟩⟩).2
  refine ⟨r,R,r0,rl,U,ou,bu,aa,gap,?_⟩
  intro z hz z0;by_contra ne
  exact TN ⟨(small hz).1,ne⟩ z0
/-- Membership in the finite covering means exactly an original analytic zero in the
chosen vertical disc, rather than a zero of a postulated square-free surrogate. -/
theorem bank_exact {F:ℂ × ℂ → ℂ}{c:ℂ}{r R:ℝ}{U:Set ℂ}(rp:0<r)(lt:r<R)
    (an:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R))
    (gap:∀w∈U,∀z∈closedBall c R,z∉ball c r→F (w,z)≠0){w:ℂ}(hw:w∈U)(z:ℂ):
    z∈rootBank F c R w ↔ z∈closedBall c R ∧ F (w,z)=0:=by
  let f:=fun z=>F (w,z)
  have hol:AnalyticOnNhd ℂ f (closedBall c R):=fun a ha=>(an _ ⟨hw,ha⟩).comp (analyticAt_const.prod analyticAt_id)
  let m:=orderAt f c R
  have ez(hz:z∈closedBall c R):m z=0 ↔ f z≠0:=by
    have nozero:meromorphicOrderAt f z≠⊤:=by
      let u:=circleMap c R 0;have um:u∈sphere c R:=circleMap_mem_sphere c (rp.trans lt).le 0
      have uc:=sphere_subset_closedBall um
      have gu:f u≠0:=gap w hw u uc (fun v=>(show dist u c<R from v.trans lt).ne um)
      apply hol.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected uc hz
      simp [(hol u uc).meromorphicOrderAt_eq,(hol u uc).analyticOrderAt_eq_zero.mpr gu]
    rw [←(hol z hz).analyticOrderAt_eq_zero,show m z=(meromorphicOrderAt f z).untop₀ from divisor_apply hol.meromorphicOn hz]
    rw [(hol z hz).meromorphicOrderAt_eq] at nozero ⊢
    cases he:analyticOrderAt f z <;> simp_all
  constructor
  · intro hz;have nn:m z≠0:=(Set.Finite.mem_toFinset _).mp hz
    have hz: z∈closedBall c R:=(divisor f (closedBall c R)).supportWithinDomain nn
    exact ⟨hz,not_ne_iff.mp (fun nz=>nn ((ez hz).mpr nz))⟩
  · rintro ⟨hz,e⟩;exact (Set.Finite.mem_toFinset _).mpr (fun ze=>((ez hz).mp ze) e)
end EAC.ResultI.Weighted15.Divisor16
end
