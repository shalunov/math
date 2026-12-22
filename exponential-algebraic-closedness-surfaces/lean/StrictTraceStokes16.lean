module
public import StrictTraceDivergence16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial MeasureTheory Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
open Normal14
variable {d n:ℕ}
def traceFlux (ψ:Vec (d+1)→ℂ) (p:Polynomial (BP (d+1))) (Z:Marking (d+1) n)
    (P:Matrix (Fin (d+1)) (Fin n) ℂ) (x:Vec (d+1)):ℂ:=
  ∑j,(-1:ℂ)^j.val*(dZ ψ x (axis j)*traceCof p Z P j x)
theorem traceFlux_fibres (ψ:Vec (d+1)→ℂ) (p:Polynomial (BP (d+1))) (Z:Marking (d+1) n)
    (P:Matrix (Fin (d+1)) (Fin n) ℂ) (x:Vec (d+1)):traceFlux ψ p Z P x=
    ∑z∈roots p x,testedFlux ψ P (coordsAlong Z (rootSheet p x z)) x:=by
  simp only [traceFlux,traceCof,testedFlux,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
theorem global_trace_stokes (p:Polynomial (BP (d+1))) (mon:p.Monic) (deg:0<p.natDegree)
    (Z:Marking (d+1) n) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (L:BP (d+1))
    (reg:finiteReg p Z (unramified L)) {e:ℝ} (ep:0<e):
    Integrable (fun x=>baseCut L e x * (traceMass p Z P x:ℂ)) ∧
    Integrable (traceFlux (baseCut L e) p Z P) ∧
    ∫x,baseCut L e x * (traceMass p Z P x:ℂ) = -∫x,traceFlux (baseCut L e) p Z P x:=by
  let ψ:=baseCut L e
  let B:=traceCof p Z P
  let F:=traceMass p Z P
  obtain ⟨hψ,comp,supp,_⟩:=base_cut_test L ep
  have op:IsOpen (unramified L):=(isOpen_ne_fun (continuous_iff_continuousAt.mpr (fun x=>(polynomial_analytic L x).continuousAt)) continuous_const).inter (torus_isOpen _)
  have main {x} (hx:x∈tsupport ψ):=traced_divergence p mon deg Z P _ op reg (supp hx)
  have rb (j x) (hx:x∈tsupport ψ):ContDiffAt ℝ 1 (B j) x:=(main hx).2.1 j
  have im:Integrable (fun x=>ψ x*(F x:ℂ)):=compact_integrable_mul_local hψ.continuous comp fun x hx=>Complex.ofRealCLM.continuous.continuousAt.comp (main hx).1
  have ib (j):Integrable (fun x=>ψ x*dZ (B j) x (axis j)):=by
    apply compact_integrable_mul_local hψ.continuous comp
    intro x hx
    have c:=(rb j x hx).continuousAt_fderiv (by simp)
    exact ((c.clm_apply continuousAt_const).sub (continuousAt_const.mul (c.clm_apply continuousAt_const))).div_const _
  have df (j):Integrable (fun x=>dZ ψ x (axis j)*B j x):=by
    have ss:=tsupport_dZ_subset ψ (axis j)
    apply compact_integrable_mul_local (dZ_continuous hψ (axis j)) (comp.of_isClosed_subset (isClosed_tsupport _) ss)
    intro x hx;exact (rb j x (ss hx)).continuousAt
  have it:Integrable (traceFlux ψ p Z P):=integrable_finsetSum (s:=Finset.univ) (fun j _=>(df j).const_mul ((-1:ℂ)^j.val))
  refine ⟨im,it,?_⟩
  have eq (x):ψ x*(F x:ℂ)=∑j,(-1:ℂ)^j.val*(ψ x*dZ (B j) x (axis j)):=by
    by_cases hx:x∈tsupport ψ
    · rw [←(main hx).2.2,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  change ∫x,ψ x*(F x:ℂ)= -∫x,∑j,(-1:ℂ)^j.val*(dZ ψ x (axis j)*B j x)
  simp_rw [eq,integral_finsetSum Finset.univ (fun j _=>(ib j).const_mul ((-1:ℂ)^j.val)),
    integral_finsetSum Finset.univ (fun j _=>(df j).const_mul ((-1:ℂ)^j.val)),
    integral_const_mul,compact_wirtinger_parts ψ _ _ comp hψ (rb _)]
  simp [Finset.sum_neg_distrib]
end EAC.ResultI.StrictCone.Trace16
end
