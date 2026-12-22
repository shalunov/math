module
public import StrictLogChart15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {d : ℕ} {W : Set (Point (d+2))}

theorem rank_from_isolation (H : Submodule ℂ (Vec (d+2))) (π : Vec (d+2) →L[ℂ] Vec (d+2))
    (ker : π.toLinearMap.ker=H) (hc:ClosedG W) (fixed:∃z,∀ w∈W,w.1=z) (a : Point (d+2)) (ta:Torus a.2)
    (φ : Vec d → Point (d+2)) (p : Vec d)
    (ph : AnalyticAt ℂ φ p) (actual : ∀ᶠ z in 𝓝 p,φ z∈W)
    (imm : Function.Injective (fderiv ℂ φ p)) (iso : ArcIsolatedAt W H (φ p))
    (logh : AnalyticAt ℂ (sheetLog a ∘ φ) p)
    (upper : ∀ᶠ z in 𝓝 p,linearRank (fderiv ℂ (π ∘ (sheetLog a ∘ φ)) z) ≤
       linearRank (fderiv ℂ (π ∘ (sheetLog a ∘ φ)) p)) :
    Function.Injective (fderiv ℂ (π ∘ (sheetLog a ∘ φ)) p) := by
  by_contra fail
  let f := π ∘ (sheetLog a ∘ φ)
  have fa : AnalyticAt ℂ f p := (π.analyticAt _).comp logh
  obtain ⟨γ,ag,gp,dn,constant⟩ := analytic_arc_of_rank_defect fa upper fail
  let x := (sheetLog a ∘ φ) ∘ γ
  have ax : AnalyticAt ℂ x 0 := logh.comp_of_eq ag gp
  have zero : x 0=sheetLog a (φ p) := congrArg (sheetLog a ∘ φ) gp
  have hp := actual.self_of_nhds
  have near : Tendsto γ (𝓝 (0:ℂ)) (𝓝 p) := gp ▸ ag.continuousAt.tendsto
  have ord : ∀ᶠ t in 𝓝 (0:ℂ),x t-x 0∈H := by
    filter_upwards [constant] with t ht
    rw [←ker]; change π (x t-x 0)=0
    rw [map_sub,zero]
    exact sub_eq_zero.mpr ht
  obtain ⟨c,fc⟩ := fixed
  have eq : (fun t=>Mero.moved (φ p) (x 0) (x t)) =ᶠ[𝓝 (0:ℂ)] (φ ∘ γ) := by
    filter_upwards [near.eventually actual] with t ht
    rw [zero]
    exact sheetLog_moved a _ _ ta (hc.1 _ hp) (hc.1 _ ht) ((fc _ hp).trans (fc _ ht).symm)
  have xi := iso x (analyticAt_pi_iff.mp ax) ord (by
    filter_upwards [eq,near.eventually actual] with t he ht; rwa [he])
  have flat : φ ∘ γ =ᶠ[𝓝 (0:ℂ)] (fun _=>φ p) := by
    filter_upwards [eq,xi] with t h hx
    rw [←h,hx]
    refine Prod.ext rfl (funext fun j=>?_)
    change (φ p).2 j * Complex.exp (((x 0)-(x 0)) j) = (φ p).2 j
    simp
  have dγ := (gp.symm ▸ ph.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 ag.differentiableAt.hasDerivAt
  have vanished := dγ.unique ((hasDerivAt_const 0 (φ p)).congr_of_eventuallyEq flat)
  rw [gp] at vanished
  exact dn (imm (vanished.trans (map_zero _).symm))

end EAC.ResultI.StrictCone
end
