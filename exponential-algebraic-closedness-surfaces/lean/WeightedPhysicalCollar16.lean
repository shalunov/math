module
public import WeightedLocalFullTest16
public import WeightedDiscTest16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}
def FullPointNormalization.D (A:FullPointNormalization F p)(i:Fin A.atlas.size):Set ℂ:=
  rootDisc A.atlas.h (A.atlas.e i)
structure TestCollar (A:FullPointNormalization F p)(G:PhysPlane→ℂ) where
  O:Set PhysPlane
  op:IsOpen O
  mem:p∈O
  r:Fin A.atlas.size→ℝ
  pos:∀i,0<r i
  sub:∀i,closedBall 0 (r i)⊆A.D i
  an:∀i,AnalyticOnNhd ℂ (G∘A.branch i) (closedBall 0 (r i))
  lift:∀i z,A.branch i z∈O→‖z‖<r i/2
  exactMass:∀χ:PhysPlane→ℝ≥0∞,support χ⊆O→
    fullTestedMass F G χ=χ p*(A.mass G:ℝ≥0∞)+
      ∑i,∑'t:branchPts A i,χ (A.branch i t.val)*((analyticOrderAt (G∘A.branch i) t.val).toNat:ℝ≥0∞)
theorem test_collar (A:FullPointNormalization F p)(ag:AnalyticAt ℂ G p):Nonempty (TestCollar A G):=by
  have ba(i):AnalyticAt ℂ (G∘A.branch i) 0:=ag.comp_of_eq (A.analytic_br i 0 (mem_ball_self (Real.exp_pos _))) (A.br0 i)
  have n(i):(A.D i)∩{z|AnalyticAt ℂ (G∘A.branch i) z}∈𝓝 0:=inter_mem (isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos _))) (ba i).eventually_analyticAt
  choose r rp sb using fun i=>Metric.nhds_basis_closedBall.mem_iff.mp (n i)
  obtain ⟨O,op,mem,mass⟩:=local_full_test A ag
  let e:=framedHomeo p A.dir A.nonzero
  have ctr:e (0,0)=p:=by change lineFrame p A.dir (0,0)=p;simp [lineFrame]
  have back:e.symm p=(0,0):=e.symm_apply_eq.mpr ctr.symm
  let cut(i:Fin A.atlas.size):Set PhysPlane:=(Prod.fst ∘ e.symm) ⁻¹' ball 0 ((r i/2)^(A.atlas.e i))
  have oc(i):IsOpen (cut i):=isOpen_ball.preimage (continuous_fst.comp e.symm.continuous)
  have cm(i):p∈cut i:=by change (e.symm p).1∈ball 0 ((r i/2)^(A.atlas.e i));rw [back];exact mem_ball_self (pow_pos (half_pos (rp i)) _)
  refine ⟨⟨O∩⋂i,cut i,op.inter (isOpen_iInter_of_finite oc),⟨mem,mem_iInter.mpr cm⟩,
    r,rp,fun i z zm=>(sb i zm).1,fun i z zm=>(sb i zm).2,?_,fun χ s=>mass χ (s.trans inter_subset_left)⟩⟩
  intro i z zm
  have m: A.branch i z∈cut i:=mem_iInter.mp zm.2 i
  change (e.symm (e (A.atlas.φ i z))).1∈ball _ _ at m
  rw [e.symm_apply_apply] at m
  change dist (0+z^(A.atlas.e i)) 0<_ at m
  rw [zero_add,dist_zero_right,norm_pow] at m
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (half_pos (rp i)).le (A.atlas.epos i).ne').mp m
theorem TestCollar.pull {A:FullPointNormalization F p}(C:TestCollar A G){χ:PhysPlane→ℝ}
    (sc:ContDiff ℝ 2 χ)(ss:support χ⊆C.O)(i:Fin A.atlas.size):
    ContDiff ℝ 2 (χ∘A.branch i) ∧ HasCompactSupport (χ∘A.branch i) ∧ tsupport (χ∘A.branch i) ⊆ ball 0 (C.r i):=by
  let g:=χ∘A.branch i
  have sup:tsupport g⊆closedBall 0 (C.r i/2):=by
    apply closure_minimal _ isClosed_closedBall
    intro z m;rw [mem_closedBall,dist_zero_right];exact (C.lift i z (ss m)).le
  have ins:=sup.trans (closedBall_subset_ball (half_lt_self (C.pos i)))
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,(isCompact_closedBall ..).of_isClosed_subset isClosed_closure sup,ins⟩
  intro t;by_cases inside:t∈A.D i
  · exact sc.contDiffAt.comp _ (((A.analytic_br i t inside).contDiffAt (n:=2)).restrict_scalars ℝ)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun m=>inside (C.sub i (ball_subset_closedBall (ins m)))))
end EAC.ResultI.Weighted15.Divisor16
end
