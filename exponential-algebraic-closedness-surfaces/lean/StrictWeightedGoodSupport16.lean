module
public import WeightedFixedSeparator15
public import WeightedWallLocalization15
public import WeightedSurfaceTrace15
public import StrictPhysicalCode15
public import StrictDeficientContact16
public import WeightedDiffuseCluster15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
open StrictCone Normal14
variable {n d:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem projected_det_forces_dominance {S:Set (Vec n)} (P:Fin d→BP n) {g:Vec d→Vec n} {u:Vec d}
    (an:AnalyticAt ℂ g u)(hit:∀ᶠz in 𝓝 u,g z∈S)(nz:polyDet P g u≠0):
    Dominant S (fun z i=>eval z (P i)):=by
  let f:=projected P g
  have af:AnalyticAt ℂ f u:=projected_analytic P an
  let D:=(fderiv ℂ f u).toLinearMap
  have ij:Function.Injective D:=LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot D).mp ((LinearMap.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr nz)))
  obtain ⟨v,av,left,right⟩:=analytic_inverse_germ af ij
  have vt:Tendsto v (𝓝 (f u)) (𝓝 u):=by simpa only [left.self_of_nhds] using av.continuousAt.tendsto
  intro h ph zero z
  obtain ⟨q,read⟩:=as_polynomial ph
  have loc:(fun y=>eval y q)=ᶠ[𝓝 (f u)] fun _=>0:=by
    filter_upwards [right,vt.eventually hit] with y ye yes
    rw [←read,←ye];exact zero _ yes
  exact (read z).trans (Phase15.constant_germ loc ▸ map_zero _)

theorem dead_projection_zero (S:Set (Vec n)) (π:Vec n→Vec d) (P Q:Fin d→BP n)
    (nd:¬Dominant S (fun z i=>eval z (P i))) (h:Vec n→ℂ):cycleCoeff S π P Q h=0:=by
  unfold cycleCoeff;apply integral_eq_zero_of_ae;apply ae_of_all;intro u
  by_cases yes:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice yes
    rw [frameTrace_eq _ (coeffForm_local h P Q) F]
    apply Finset.sum_eq_zero;intro j _
    have hit:∀ᶠv in 𝓝 u,F.g j v∈S:=F.good.mono (fun v hv=>(show F.g j v∈S∩π ⁻¹' {v} from hv.2.2 ▸ mem_range_self j).1)
    have zero:polyDet P (F.g j) u=0:=by by_contra nz;exact nd (projected_det_forces_dominance P (F.good.self_of_nhds.1 j) hit nz)
    simp [coeffForm,zero]
  · simp [frameTrace,yes]

theorem leading_of_gap {A:I→Vec n→L[ℂ]ℂ} {i j:I} {x:Vec n} (g:pairGap A i j x=0):leadingFace A i j x:=by
  obtain ⟨a,b⟩:=(pairGap_zero A i j x).mp g
  exact ⟨a.trans b.symm,fun s=>(le_scoreMax A s x).trans_eq a.symm⟩

theorem good_support_test {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (π:Vec n→Vec 2) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (h:Vec n→ℂ) (hc:Continuous h) (hk:HasCompactSupport h)
    (away:tsupport h⊆(goodContacts S A B)ᶜ):wallCurrent S π emptyRows emptyRows h A B=0:=by
  let alive (s:Pairs I J):=Dominant S (fun z=>![(A s.1.1-A s.1.2) z,(B s.2.1-B s.2.2) z])
  apply wall_support_test pr (prime_usual_closed pr) up π emptyRows emptyRows A B h hc hk alive
  · intro i j k l dead f
    rw [surface_bank];apply dead_projection_zero;convert dead using 2
    funext z s;fin_cases s <;>simp [edgePolys]
  · intro i j k l yes x hx xs ng
    have g:=pairGap_nonneg A i j x;have t:=pairGap_nonneg B k l x
    exact away hx ⟨xs,i,j,k,l,yes,leading_of_gap (by linarith),leading_of_gap (by linarith)⟩
end EAC.ResultI.Weighted15.Fan
end
