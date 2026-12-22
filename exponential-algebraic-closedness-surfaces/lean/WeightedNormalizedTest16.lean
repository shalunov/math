module
public import WeightedBranchIsolation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:ℂ × ℂ → ℂ}{b c:ℂ}
/-- Perturbed tests with regular preimages on the normalized curve are *isolated
in the original ambient equations*, even if the original equation itself has
identically vanishing gradient along the whole component. -/
theorem DiscAtlas.isolated_test (A:DiscAtlas F b c)(i:Fin A.size){t:ℂ}
    (t0:t∈rootDisc A.h (A.e i) \ {0})(inR:A.f i t∈ball c A.R)(G:ℂ × ℂ→ℂ)
    (hol:AnalyticAt ℂ (G ∘ A.φ i) t)(non:deriv (G ∘ A.φ i) t≠0):
    ∀ᶠp in 𝓝 (A.φ i t),F p=0→G p=G (A.φ i t)→p=A.φ i t:=by
  let g:=G ∘ A.φ i
  let k:=fun w=>g w-g t
  have ka:AnalyticAt ℂ k t:=hol.sub analyticAt_const
  have nz:¬k=ᶠ[𝓝 t] 0:=by
    intro e
    have de:=e.deriv_eq
    change deriv k t=deriv (fun _:ℂ=>0) t at de
    rw [show deriv k t=deriv g t by dsimp [k];rw [deriv_sub_const],deriv_const] at de;exact non de
  obtain ⟨N,hn,si⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ka.eventually_eq_zero_or_eventually_ne_zero.resolve_left nz)
  obtain ⟨U,us,uo,ut⟩:=_root_.mem_nhds_iff.mp hn
  filter_upwards [A.local_inverse i t0 uo ut,(isOpen_ball.preimage continuous_snd).mem_nhds (show (A.φ i t).2∈ball c A.R from inR)] with p h close
  intro fp gp
  obtain ⟨s,su,eq⟩:=h (ball_subset_closedBall close) fp
  have se:s=t:=by
    by_contra ne;apply si ⟨us su,ne⟩;change G (A.φ i s)-G (A.φ i t)=0;rw [eq,gp,sub_self]
  rw [se] at eq;exact eq.symm
/-- Valid on a whole neighborhood per normalized branch, simultaneously for
all perturbed levels and every regular preimage there. -/
theorem DiscAtlas.perturbed_isolated (A:DiscAtlas F b c)(i:Fin A.size)(G:ℂ × ℂ→ℂ)
    (hol:AnalyticAt ℂ G (b,c)):
    ∀ᶠt in 𝓝 (0:ℂ),t≠0→deriv (G ∘ A.φ i) t≠0→
      ∀ᶠp in 𝓝 (A.φ i t),F p=0→G p=G (A.φ i t)→p=A.φ i t:=by
  let D:=rootDisc A.h (A.e i)
  have inside:(0:ℂ)∈D:=mem_ball_self (Real.exp_pos _)
  have eq:A.φ i 0=(b,c):=by simp [DiscAtlas.φ,parametrization,zero_pow (A.epos i).ne',A.center]
  have a:=A.analytic_φ i 0 inside
  have gg:AnalyticAt ℂ (G ∘ A.φ i) 0:=hol.comp_of_eq a eq
  have hR:∀ᶠt in 𝓝 (0:ℂ),A.f i t∈ball c A.R:=(A.analytic i 0 inside).continuousAt.eventually ((isOpen_ball.mem_nhds (by rw [A.center];exact mem_ball_self A.Rpos)))
  filter_upwards [gg.eventually_analyticAt,hR,isOpen_ball.mem_nhds inside] with t ht h1 td
  exact fun tn gn=>A.isolated_test i ⟨td,tn⟩ h1 G ht gn
end EAC.ResultI.Weighted15.Divisor16
end
