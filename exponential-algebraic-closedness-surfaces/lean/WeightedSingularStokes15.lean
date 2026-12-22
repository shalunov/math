module
public import WeightedCutTest15
public import WeightedBdryIntegrable15
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15
open StrictCone (cRad)
variable {n r:ℕ}

/-- Stokes on the actual singular affine graph in a generically finite
polynomial projection: the scalar test need not avoid any exceptional fiber. -/
theorem singular_mixed_stokes (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id ((r+1)+1))
    (π:Vec n→Vec (r+1)) (cp:Continuous π) (f:MvPolynomial (Fin n) ℂ) (D:MvPolynomial (Fin (r+1)) ℂ)
    (nd:D≠0) (nf:∃x∈S,eval x f≠0) (eq:∀x∈S,eval x f=eval (π x) D)
    (atlas:∀u,eval u D≠0→Nonempty (FiberFrame S π u))
    (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ) (hs:HasCompactSupport ψ)
    (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ):
    (∫u,frameTrace S π (graphBdry ψ p q) u)=0:=by
  let ε:=fun m:ℕ=>1/((m:ℝ)+1)
  have ep (m):0<ε m:=by dsimp [ε];positivity
  have el:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let H:=frameTrace S π (graphBdry ψ p q)
  let Hm:=fun m=>frameTrace S π (graphBdry (cutTest (ε m) f ψ) p q)
  let E:=fun m=>frameTrace S π (errDensity ψ f p q (ε m))
  let ρ:=fun m (u:Vec (r+1))=>cRad (ε m) (eval u D)
  let A:=fun m (u:Vec (r+1))=>ρ m u*H u
  have integ:Integrable H volume:=bdry_integrable S pr up π ψ sm hs p q
  have intm (m):Integrable (Hm m) volume:=bdry_integrable S pr up π _ (cutTest_c1 _ _ _ sm) (cutTest_comp _ _ _ hs) p q
  have cm (m):Continuous (ρ m):=(StrictCone.cRad_c1 _).continuous.comp D.continuous_eval
  have am (m):AEStronglyMeasurable (A m) volume:=(cm m).aestronglyMeasurable.mul integ.aestronglyMeasurable
  have ub (m u):‖A m u‖≤‖H u‖:=by
    dsimp [A];rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (cRad_bound ..)
  have ia (m):Integrable (A m) volume:=integ.mono (am m) (ae_of_all _ (ub m))
  have point:∀ᵐ u:Vec (r+1),Tendsto (fun m=>A m u) atTop (𝓝 (H u)):=by
    have ae:∀ᵐ u:Vec (r+1),eval u D≠0:=generic_polynomial_ae _ (fun _=>volume) D nd
    filter_upwards [ae] with u hu
    simpa [A,ρ] using (cRad_limit hu ε ep el).mul_const (H u)
  have ma:Tendsto (fun m=>∫u,A m u) atTop (𝓝 (∫u,H u)):=tendsto_integral_of_dominated_convergence _ am integ.norm (fun m=>ae_of_all _ (ub m)) point
  have no (m):(∫u,Hm m u)=0:=by
    apply supported_mixed_stokes S (StrictCone.prime_usual_closed pr) π cp _ (cutTest_c1 _ _ _ sm) (cutTest_comp _ _ _ hs) p q
    intro x xs mem;apply atlas;rw [←eq x xs];exact cutTest_mem (ep m) f ψ mem
  have ee (m):E m=fun u=>Hm m u-A m u:=by
    funext u;have h:=trace_cut_split S π (ε m) f D eq ψ sm p q u
    change Hm m u=A m u+E m u at h;rw [h];ring
  have ez:Tendsto (fun m=>∫u,E m u) atTop (𝓝 0):=by
    apply tendsto_zero_iff_enorm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ=>(0:ℝ≥0∞)) tendsto_const_nhds
      (err_lintegral_lim S pr up π ψ sm.continuous hs f nf p q ε ep el)
      (fun _=>bot_le) (fun m=>enorm_integral_le_lintegral_enorm (E m))
  have split (m):(∫u,E m u)=-(∫u,A m u):=by rw [ee,integral_sub (intm m) (ia m),no,zero_sub]
  have az:Tendsto (fun m=>∫u,A m u) atTop (𝓝 0):=by simpa only [split,neg_neg,neg_zero] using ez.neg
  exact tendsto_nhds_unique ma az

/-- No choice of desingularization, affine étale atlas, SNC model, or missing
branch-locus integrability hypothesis is needed. One polynomial projection
captures the compactly supported mixed test identities simultaneously. -/
theorem affine_mixed_stokes (S:Set (Vec n)) (pr:ClosedPrime S) (lo:AtLeast S id (r+1)) (up:¬AtLeast S id ((r+1)+1)):
    ∃(P:Fin (r+1)→MvPolynomial (Fin n) ℂ) (D:MvPolynomial (Fin (r+1)) ℂ),D≠0 ∧
      let π:=fun (x:Vec n) i=>eval x (P i)
      (∃x∈S,eval (π x) D≠0) ∧ (∀u,eval u D≠0→Nonempty (FiberFrame S π u)) ∧
      ∀(ψ:Vec n→ℂ),ContDiff ℝ 1 ψ→HasCompactSupport ψ→
      ∀(p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ),
        Integrable (frameTrace S π (graphBdry ψ p q)) volume ∧ (∫u,frameTrace S π (graphBdry ψ p q) u)=0:=by
  obtain ⟨P,D,nd,ng,atlas⟩:=affine_generic_atlas S pr lo up
  let π:=fun (x:Vec n) i=>eval x (P i)
  let f:=aeval P D
  have eq (x:Vec n):eval x f=eval (π x) D:=comp_aeval_apply P (aeval x) D
  have nf:∃x∈S,eval x f≠0:=by simpa only [eq] using ng
  have af (u:Vec (r+1)) (du:eval u D≠0):Nonempty (FiberFrame S π u):=by
    obtain ⟨J,g,h⟩:=atlas u du;exact ⟨⟨J,g,h⟩⟩
  refine ⟨P,D,nd,ng,af,fun ψ sm hs p q=>⟨bdry_integrable S pr up π ψ sm hs p q,?_⟩⟩
  exact singular_mixed_stokes S pr up π (continuous_pi fun i=>(P i).continuous_eval) f D nd nf (fun x _=>eq x) af ψ sm hs p q
end EAC.ResultI.Weighted15
end
