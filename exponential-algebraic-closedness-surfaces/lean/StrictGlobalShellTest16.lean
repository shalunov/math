module
public import StrictShellLog16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
def baseFlux (M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(χ η g:ℝ→ℝ)(s b l v:Vec (n+1)→ℝ)(x:Vec (n+1)):ℝ:=
  betaS χ η g (s x) (b x) (l x)*HermitianPair M s v x+betaB χ η g (s x) (b x) (l x)*HermitianPair M b v x+
  betaL χ η g (s x) (b x) (l x)*HermitianPair M l v x+shellTest χ η g s b l x*shellLevi M v x
/-- Scalar compact windows yield an actual ambient C∞ compact test by extension
by zero on the good open stratum. No unproved ambient Stokes, no boundary term. -/
theorem global_test_stokes {μ:Measure (Vec (n+1))}{M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ}
    (cl:∀j,RowClosed μ (fun i=>M i j))(li:∀i j,LocallyIntegrable (M i j) μ)
    (χ η g:ℝ→ℝ)(ch:ContDiff ℝ ∞ χ)(et:ContDiff ℝ ∞ η)(gg:ContDiff ℝ ∞ g)
    (s b l v:Vec (n+1)→ℝ){D K:Set (Vec (n+1))}(op:IsOpen D)(kc:IsCompact K)(inside:K⊆D)
    (support:∀x∈D,s x∈tsupport χ→b x∈tsupport η→l x-s x∈tsupport g→x∈K)
    (geom:∀x∈D,ContDiffAt ℝ ∞ s x ∧ ContDiffAt ℝ ∞ b x ∧ ContDiffAt ℝ ∞ l x ∧ ContDiffAt ℝ ∞ v x)
    (ae:∀ᵐx ∂μ,x∈D): (∫x,baseFlux M χ η g s b l v x ∂μ)=0:=by
  let T:=shellTest χ η g s b l
  let H:=D.indicator T
  have off x(hx:x∉K):H x=0:=by
    by_cases dg:x∈D
    · rw [show H x=T x from indicator_of_mem dg _]
      by_contra non;change χ (s x)*η (b x)*g (l x-s x)≠0 at non
      exact hx (support x dg (subset_closure (left_ne_zero_of_mul (left_ne_zero_of_mul non)))
          (subset_closure (right_ne_zero_of_mul (left_ne_zero_of_mul non))) (subset_closure (right_ne_zero_of_mul non)))
    · exact indicator_of_notMem dg _
  have sk:tsupport H⊆K:=closure_minimal (fun x hx=>by_contra (fun no=>hx (off x no))) kc.isClosed
  have hk:HasCompactSupport H:=kc.of_isClosed_subset (isClosed_tsupport _) sk
  have localEq {x}(hx:x∈D):H=ᶠ[𝓝 x]T:=Filter.mem_of_superset (op.mem_nhds hx) (fun _ dg=>indicator_of_mem dg _)
  have hs:ContDiff ℝ ∞ H:=by
    rw [contDiff_iff_contDiffAt];intro x;by_cases xd:x∈D
    · obtain ⟨sc,bc,lc,_⟩:=geom x xd
      have tt:ContDiffAt ℝ ∞ T x:=((ch.contDiffAt.comp x sc).mul (et.contDiffAt.comp x bc)).mul (gg.contDiffAt.comp x (lc.sub sc))
      exact tt.congr_of_eventuallyEq (localEq xd)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun hx=>xd (inside (sk hx))))
  have zz:=compact_stokes cl li H v hs hk (fun x hx=>(geom x (inside (sk hx))).2.2.2)
  rw [←zz];apply integral_congr_ae;filter_upwards [ae] with x xd
  have gh:gradient H x=gradient T x:=by
    have ee:lift H=ᶠ[𝓝 x]lift T:=(localEq xd).mono fun z hz=>congrArg Complex.ofReal hz
    ext i;change dz i (lift H) x=dz i (lift T) x;rw [dz_eq,dz_eq];simp only [StrictCone.dZ,ee.fderiv_eq]
  have p:HermitianPair M H v x=HermitianPair M T v x:=by simp only [HermitianPair,gh]
  obtain ⟨sc,bc,lc,_⟩:=geom x xd
  rw [p,(localEq xd).self_of_nhds]
  exact (congrArg (fun z=>z+T x*shellLevi M v x) (pair_test M χ η g s b l v (sc.differentiableAt (by simp)) (bc.differentiableAt (by simp))
       (lc.differentiableAt (by simp)) (ch.differentiable (by simp) _) (et.differentiable (by simp) _) (gg.differentiable (by simp) _))).symm
end EAC.ResultI.Weighted15.Shell16
end
