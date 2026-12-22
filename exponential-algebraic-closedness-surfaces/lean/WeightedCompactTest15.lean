module
public import WeightedSliceWall15
public import WeightedAbsApprox15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

theorem compact_plateau (K:Set (Vec n)) (hc:IsCompact K):
    ∃ρ:Vec n→ℝ, Smooth (fun y=>(ρ y:ℂ)) ∧ HasCompactSupport ρ ∧
      (∀y,0≤ρ y ∧ ρ y≤1) ∧ ∀y∈K,ρ y=1:=by
  let D:=fun y:Vec n=>∑j:Fin n,Complex.normSq (y j)
  have ds:ContDiff ℝ ∞ D:=by
    apply ContDiff.sum;intro j _
    have e:ContDiff ℝ ∞ (fun y:Vec n=>y j):=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℂ) j).contDiff
    have cr:=Complex.reCLM.contDiff.comp e
    have ci:=Complex.imCLM.contDiff.comp e
    exact (cr.mul cr).add (ci.mul ci)
  obtain ⟨M,hm⟩:=hc.bddAbove_image ds.continuous.continuousOn
  let R:=max 1 M
  have r1:1≤R:=le_max_left .. 
  let ρ:=fun y=>Real.smoothTransition (R+1-D y)
  have sm:ContDiff ℝ ∞ ρ:=Real.smoothTransition.contDiff.comp (contDiff_const.sub ds)
  refine ⟨ρ,Complex.ofRealCLM.contDiff.comp sm,?_,fun y=>⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vec n) (R+1))
    intro y hy;rw [Metric.mem_closedBall,dist_zero_right];apply (pi_norm_le_iff_of_nonneg (by linarith:0≤R+1)).mpr
    have h:0<R+1-D y:=lt_of_not_ge (fun le=>hy (Real.smoothTransition.zero_of_nonpos le))
    intro j
    have one:Complex.normSq (y j)≤D y:=Finset.single_le_sum (fun k _=>Complex.normSq_nonneg (y k)) (Finset.mem_univ j)
    rw [Complex.normSq_eq_norm_sq] at one
    nlinarith [norm_nonneg (y j),sq_nonneg (‖y j‖-1)]
  · intro y yk;apply Real.smoothTransition.one_of_one_le
    have le:D y≤R:=(hm (mem_image_of_mem _ yk)).trans (le_max_right ..);linarith

theorem active_compact_test (y:Vec n):∃f:Vec n→ℂ,Smooth f ∧ HasCompactSupport f ∧ f y=1:=by
  obtain ⟨g,gs,gc,_,eq⟩:=compact_plateau ({y}) (isCompact_singleton)
  refine ⟨fun x=>(g x:ℂ),gs,gc.comp_left (by simp : (0:ℝ)=(0:ℂ)),?_⟩
  simp [eq y (mem_singleton _)]
end EAC.ResultI.Weighted15
end
