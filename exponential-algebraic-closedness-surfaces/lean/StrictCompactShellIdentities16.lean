module
public import StrictCylinderShell16
public import StrictGlobalShellTest16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
def spatialRadius (e:Fin n→ℕ)(p:ℂ)(ε:ℝ)(a L:ℕ)(shift:ℝ)(x:Vec (n+1)):ℝ:=flatRadius e p ε a L (tailVec x)+shift
def firstIntegrand (M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(χ η g:ℝ→ℝ)(s b l:Vec (n+1)→ℝ)(x:Vec (n+1)):ℝ:=
  betaS χ η g (s x) (b x) (l x)*HermitianPair M s s x+betaB χ η g (s x) (b x) (l x)*HermitianPair M b s x+
  betaL χ η g (s x) (b x) (l x)*HermitianPair M l s x+shellTest χ η g s b l x*shellLevi M s x
def secondIntegrand (M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(χ η g:ℝ→ℝ)(s b l:Vec (n+1)→ℝ)(x:Vec (n+1)):ℝ:=
  betaS χ η g (s x) (b x) (l x)*HermitianPair M l s x+betaB χ η g (s x) (b x) (l x)*HermitianPair M b l x+
  betaL χ η g (s x) (b x) (l x)*HermitianPair M l l x-shellTest χ η g s b l x*HermitianPair M l l x
/-- Both actual pre-factorization shell identities for the two-block weighted
radius (ordinary is w=e=1). No smoothness of a global singular model needed.
The b-derivative terms are retained rather than being declared zero by parity. -/
theorem compact_shell_identities {μ:Measure (Vec (n+1))}{M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ}
    (cl:∀j,RowClosed μ (fun i=>M i j))(li:∀i j,LocallyIntegrable (M i j) μ)
    (positive:∀ᵐx ∂μ,∀u,PositiveValue (rowForm (fun i j=>M i j x) u u))(ae:∀ᵐx ∂μ,x∈goodCylinder n)
    (w e:Fin n→ℕ)(a L:ℕ)(ap:0<a)(lp:0<L)(deg:∀i,w i*e i=L)(p:ℂ){ε:ℝ}(ep:0<ε)(shift:ℝ)
    (χ η g:ℝ→ℝ)(ch:ContDiff ℝ ∞ χ)(et:ContDiff ℝ ∞ η)(gg:ContDiff ℝ ∞ g)
    (ck:HasCompactSupport χ)(ek:HasCompactSupport η)(gk:HasCompactSupport g):
    let s:=spatialRadius e p ε a L shift
    let l:=logLinear (timeIm (n:=n))
    (∫x,firstIntegrand M χ η g s timeReal l x ∂μ)=0 ∧ (∫x,secondIntegrand M χ η g s timeReal l x ∂μ)=0:=by
  intro s l
  let S:=fun z:Vec n=>flatRadius e p ε a L z+shift
  have sm(z:Vec n)(nz:z≠0):ContDiffAt ℝ ∞ S z:=(flat_radius_smooth e p ep a L nz).add contDiffAt_const
  have ann(I:Set ℝ):=spatial_shell (I:=I) w e L lp deg S (a:ℝ) (by exact_mod_cast ap) (fun z nz=>(sm z nz).continuousAt)
     (fun z nz t=>by 
       have ex:=flat_radius_scale w e L lp deg p (Real.exp t:ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') ep a nz
       simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp] at ex
       dsimp only [S];rw [ex];ring)
  obtain ⟨K,kc,kd,ks⟩:=cylinder_shell S (fun I ic=>ann I ic) ck ek gk
  have js (x:Vec (n+1))(hx:x∈goodCylinder n):ContDiffAt ℝ ∞ s x:=
    (sm _ hx.1).comp x (ContinuousLinearMap.pi (R:=ℝ) (fun i:Fin n=>ContinuousLinearMap.proj (φ:=fun _:Fin (n+1)=>ℂ) i.succ)).contDiff.contDiffAt
  have jb (x:Vec (n+1)):ContDiffAt ℝ ∞ timeReal x:=Complex.reCLM.contDiff.contDiffAt.comp x
     (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℂ) 0).contDiff.contDiffAt
  have jl (x:Vec (n+1))(hx:x∈goodCylinder n):ContDiffAt ℝ ∞ l x:=
    (Real.contDiffAt_log.mpr hx.2).comp x timeIm.contDiff.contDiffAt
  refine ⟨global_test_stokes cl li _ _ _ ch et gg _ _ _ _ good_open kc kd ks (fun x hx=>⟨js x hx,jb x,jl x hx,js x hx⟩) ae,?_⟩
  have sec:=global_test_stokes cl li χ η g ch et gg s timeReal l l good_open kc kd ks (fun x hx=>⟨js x hx,jb x,jl x hx,jl x hx⟩) ae
  rw [←sec];apply integral_congr_ae;filter_upwards [positive,ae] with x px hx
  have pr:HermitianPair M s l x=HermitianPair M l s x:=by
    unfold HermitianPair;rw [row_hermitian _ px (gradient l x) (gradient s x),Complex.conj_re]
  simp only [firstIntegrand,secondIntegrand,baseFlux,pr,show shellLevi M l x= -HermitianPair M l l x from levi_log_pair M timeIm hx.2];ring
end EAC.ResultI.Weighted15.Shell16
end
