module
public import StrictShellCutBounds16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace EAC.ResultI.Weighted15.Shell16
/-- Uniform C¹ truncations on the supported negative half-line, with both
integrals converging for every finite measure simultaneously. -/
theorem truncate_tests {g:ℝ→ℝ}(tg:ShellTest g):
    ∃G:ℕ→ℝ→ℝ,(∀k,ContDiff ℝ ∞ (G k) ∧ HasCompactSupport (G k)) ∧
      ∀(ν:Measure ℝ)[IsFiniteMeasure ν],ν (Ioi 0)=0→
        Tendsto (fun k=>∫y,G k y ∂ν) atTop (𝓝 (∫y,g y ∂ν)) ∧
        Tendsto (fun k=>∫y,deriv (G k) y ∂ν) atTop (𝓝 (∫y,deriv g y ∂ν)):=by
  let G:=truncated g
  obtain ⟨K,D,size,dsize⟩:=trunc_bounds tg
  refine ⟨G,fun k=>⟨trunc_smooth tg.1 k,trunc_compact g k⟩,?_⟩
  intro ν inst nz
  have supp:∀ᵐy ∂ν,y≤0:=by apply ae_iff.mpr;simpa only [not_le,Set.Ioi] using nz
  refine ⟨tendsto_integral_of_dominated_convergence (fun _=>K) (fun k=>(trunc_smooth tg.1 k).continuous.aestronglyMeasurable) (integrable_const _) (fun k=>ae_of_all _ (size k)) (ae_of_all _ (fun y=>?_)),
    tendsto_integral_of_dominated_convergence (fun _=>D) (fun k=>((trunc_smooth tg.1 k).continuous_deriv (by simp)).aestronglyMeasurable) (integrable_const _) (fun k=>supp.mono (fun y hy=>dsize k y hy)) (ae_of_all _ (fun y=>?_))⟩
  · exact tendsto_const_nhds.congr' ((trunc_agrees g y).mono fun k hk=>hk.self_of_nhds.symm)
  · exact tendsto_const_nhds.congr' ((trunc_agrees g y).mono fun k hk=>hk.deriv_eq.symm)
end EAC.ResultI.Weighted15.Shell16
end
