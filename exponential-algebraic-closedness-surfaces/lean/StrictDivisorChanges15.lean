module
public import StrictDivisorCharts15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone.Atlas15
variable {M:Type} [TopologicalSpace M] {d:ℕ}

/-- At every point of overlap, not merely its nonboundary points, the
transition on a divisor is the actual restriction of the ambient chart
change followed by deletion of its normal coordinate. -/
theorem divisor_transition (D:Set M) (a b:D) (ea eb:Chart M d) (j k:Fin (d+1))
    (ha:∀m∈ea.source,m∈D ↔ ea m j=0) (hb:∀m∈eb.source,m∈D ↔ eb m k=0)
    (y:Vec d) (hy:faceLift j y∈ea.target) :
    (divisorChart D b eb k hb) ∘ (divisorChart D a ea j ha).symm =ᶠ[𝓝 y]
      (faceProj k) ∘ (eb ∘ ea.symm) ∘ (faceLift j) := by
  have op : IsOpen ((faceLift j) ⁻¹' ea.target) := ea.open_target.preimage (faceLift j).continuous
  filter_upwards [op.mem_nhds hy] with z hz
  simp only [Function.comp_apply,divisorChart_apply,divisorChart_inv D a ea j ha hz,faceProj_apply]

theorem divisor_transition_analytic (D:Set M) (a b:D) (ea eb:Chart M d) (j k:Fin (d+1))
    (ha:∀m∈ea.source,m∈D ↔ ea m j=0) (hb:∀m∈eb.source,m∈D ↔ eb m k=0)
    (y:Vec d) (hy:faceLift j y∈ea.target) (an:AnalyticAt ℂ (eb ∘ ea.symm) (faceLift j y)) :
    AnalyticAt ℂ ((divisorChart D b eb k hb) ∘ (divisorChart D a ea j ha).symm) y :=
  (((faceProj k).analyticAt _).comp (an.comp ((faceLift j).analyticAt _))).congr
    (divisor_transition D a b ea eb j k ha hb y hy).symm

/-- Analytic inverse transitions imply an invertible differential, rather
than imposing that differential as a further atlas assumption. -/
theorem ambient_transition_surjective (ea eb:Chart M d) (x:E d) (xt:x∈ea.target) (xs:ea.symm x∈eb.source)
    (a:DifferentiableAt ℂ (eb ∘ ea.symm) x)
    (b:DifferentiableAt ℂ (ea ∘ eb.symm) (eb (ea.symm x))) :
    Function.Surjective (fderiv ℂ (eb ∘ ea.symm) x) := by
  let f:=eb ∘ ea.symm
  let g:=ea ∘ eb.symm
  let y:=f x
  have yt:y∈eb.target:=eb.map_source xs
  have gx:g y=x:=by simp [g,y,f,eb.left_inv xs,ea.right_inv xt]
  have sub : eb.symm y∈ea.source := by simpa [y,f,eb.left_inv xs] using ea.map_target xt
  have ret : f ∘ g =ᶠ[𝓝 y] id := by
    filter_upwards [eb.open_target.mem_nhds yt, (eb.continuousAt_symm yt).eventually (ea.open_source.mem_nhds sub)]
      with v hv hvs
    simp [f,g,ea.left_inv hvs,eb.right_inv hv]
  have aa:DifferentiableAt ℂ f (g y):=gx ▸ a
  have bb:DifferentiableAt ℂ g y:=b
  have deriv := (aa.hasFDerivAt.comp y bb.hasFDerivAt).congr_of_eventuallyEq ret.symm
  have L := deriv.fderiv
  rw [fderiv_id,gx] at L
  intro t;refine ⟨fderiv ℂ g y t,?_⟩
  exact (congrArg (fun A:E d →L[ℂ] E d=>A t) L).symm

end EAC.ResultI.StrictCone.Atlas15
end
