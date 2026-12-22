module
public import StrictShellCollar16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
/-- The true, fixed angular cutoff selecting the flat (not merely smooth)
piece on every finite weighted ray of the wall support. -/
theorem flat_cone_bank (w e:Fin n→ℕ)(L:ℕ)(deg:∀i,w i*e i=L)(T:Set (Vec n))(fin:T.Finite):
    ∃p:ℕ,∃ε:ℝ,0<ε ∧ ∀z∈weightedSat w T,z≠0→2*ε<radialRatio e (p:ℂ) z:=by
  let T':=T\{0}
  have ff:T'.Finite:=fin.sdiff
  have ne:∀z∈T',z≠0:=fun z hz h=>hz.2 (by simp [h])
  obtain ⟨p,sep⟩:=separating_weighted_pencil w e L deg T' ff ne
  obtain ⟨ε,ep,small⟩:=finite_positive_floor ff (radialRatio e (p:ℂ)) (fun z hz=>
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sep z (subset_weightedSat w hz)))) (radial_mass_pos _ (ne z hz)))
  refine ⟨p,ε,ep,?_⟩
  rintro _ ⟨z,hz,t,tn,rfl⟩ zn
  have nz:z≠0:=by intro zero;apply zn;ext i;simp [weightScale,zero]
  rw [radial_ratio_scale w e L deg _ t tn]
  exact small z ⟨hz,by simpa using nz⟩
/-- Near the actual real wall the signed curvature of this exact flat
radius vanishes on the entire normalized part of the physical support.
No global manifold, unproved logarithmic Stokes or compact angular range used. -/
theorem physical_flatness (w e:Fin n→ℕ)(a L:ℕ)(ap:0<a)(lp:0<L)(deg:∀i,w i*e i=L)
    (D:Set (Vec (n+1)))(dc:IsClosed D)(T:Set (Vec n))(fin:T.Finite)
    (rays:∀x∈D,timeIm x=0→tailVec x≠0→tailVec x∈weightedSat w T):
    ∃p:ℕ,∃ε:ℝ,0<ε ∧ ∀shift:ℝ,∃edge:ℝ,∀M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ,∀x∈D,x∈goodCylinder n→
      shellZ (spatialRadius e (p:ℂ) ε a L shift) timeReal x∈shellCell→
      shellY (spatialRadius e (p:ℂ) ε a L shift) (logLinear timeIm) x<edge→
      shellLevi M (spatialRadius e (p:ℂ) ε a L shift) x=0:=by
  obtain ⟨p,ε,ep,high⟩:=flat_cone_bank w e L deg T fin
  refine ⟨p,ε,ep,?_⟩;intro shift
  let S:=fun z:Vec n=>flatRadius e (p:ℂ) ε a L z+shift
  have sm(z:Vec n)(nz:z≠0):ContDiffAt ℝ ∞ S z:=(flat_radius_smooth e (p:ℂ) ep a L nz).add contDiffAt_const
  obtain ⟨K,kc,kn,covers⟩:=spatial_shell w e L lp deg S (a:ℝ) (by exact_mod_cast ap) (fun z nz=>(sm z nz).continuousAt)
     (fun z nz t=>by
       have ex:=flat_radius_scale w e L lp deg (p:ℂ) (Real.exp t:ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') ep a nz
       simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp] at ex
       dsimp only [S];rw [ex];ring) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  let G:Set (Vec (n+1)):={x|tailVec x≠0 ∧ 2*ε<radialRatio e (p:ℂ) (tailVec x)}
  have go:IsOpen G:=by
    rw [isOpen_iff_mem_nhds];intro x hx
    have ct:ContinuousAt (tailVec (n:=n)) x:=(tail_analytic x).continuousAt
    exact (ct.eventually_ne hx.1).and (((radial_ratio_smooth e (p:ℂ) hx.1).continuousAt.comp ct).eventually (lt_mem_nhds hx.2))
  obtain ⟨edge,protect⟩:=collar_separation S D G dc go (fun x xd xt xn=>⟨xn,high _ (rays x xd xt xn) xn⟩) kc kn covers
  refine ⟨edge,?_⟩;intro M x xd good rect low
  have h:=protect x xd good rect low
  exact flat_contraction M e (p:ℂ) ep a L shift h.1 h.2
end EAC.ResultI.Weighted15.Shell16
end
