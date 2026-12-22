module
public import StrictFlatHessian16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
/-- A compact physical collar in the normalized coordinate rectangle, INCLUDING
the real time wall. Unlike the shell for compact angular tests, this collar still
contains all possible y→−∞ limits. -/
theorem compact_collar (S:Vec n→ℝ){K:Set (Vec n)}(kc:IsCompact K)(kn:∀z∈K,z≠0)
    (kcovers:∀z≠0,S z∈Icc 0 1→z∈K):
    ∃C:Set (Vec (n+1)),IsCompact C ∧ (∀x∈C,tailVec x≠0) ∧ ∀x,tailVec x≠0→
    (S (tailVec x),timeReal x)∈shellCell→|timeIm x|≤1→x∈C:=by
  let E:=fun r:(ℝ×ℝ)×Vec n=>timePair (⟨r.1.1,r.1.2⟩:ℂ) r.2
  have ec:Continuous E:=by
    apply continuous_pi;intro i;refine Fin.cases ?_ (fun j=>?_) i
    · exact Complex.equivRealProdCLM.symm.continuous.comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  refine ⟨E '' ((Icc 0 1×ˢIcc (-1) 1)×ˢK),((isCompact_Icc.prod isCompact_Icc).prod kc).image ec,?_,?_⟩
  · rintro _ ⟨⟨⟨b,r⟩,z⟩,h,rfl⟩;exact kn _ h.2
  · intro x xn rect xt
    refine ⟨((timeReal x,timeIm x),tailVec x),⟨⟨rect.2,abs_le.mp xt⟩,kcovers _ xn rect.1⟩,?_⟩
    funext i;refine Fin.cases ?_ (fun j=>rfl) i;rfl
theorem collar_separation (S:Vec n→ℝ)(D G:Set (Vec (n+1)))(dc:IsClosed D)(go:IsOpen G)
    (wall:∀x∈D,timeIm x=0→tailVec x≠0→x∈G){K:Set (Vec n)}(kc:IsCompact K)(kn:∀z∈K,z≠0)
    (kcovers:∀z≠0,S z∈Icc 0 1→z∈K):
    ∃edge:ℝ,∀x∈D, x∈goodCylinder n→(S (tailVec x),timeReal x)∈shellCell→
      logLinear timeIm x-S (tailVec x)<edge→x∈G:=by
  obtain ⟨C,cc,cn,cover⟩:=compact_collar S kc kn kcovers
  let bad:=(C∩D)∩Gᶜ
  have bc:IsCompact bad:=(cc.inter_right dc).inter_right go.isClosed_compl
  have nz:∀x∈bad,0 < |timeIm x|:=by
    intro x hx;apply abs_pos.mpr;intro zero;exact hx.2 (wall _ hx.1.2 zero (cn _ hx.1.1))
  obtain ⟨δ,dp,bd⟩:=bc.exists_forall_le' (continuous_abs.comp timeIm.continuous).continuousOn nz
  let r:=min δ 1
  have rp:0<r:=lt_min dp zero_lt_one
  refine ⟨Real.log r-1,?_⟩
  intro x xd good rect low
  have log:Real.log |timeIm x|<Real.log r:=by
    rw [Real.log_abs];change Real.log (timeIm x)-S (tailVec x)<_ at low
    linarith [rect.1.2]
  have small:|timeIm x|<r:=(Real.log_lt_log_iff (abs_pos.mpr good.2) rp).mp log
  have xc:=cover x good.1 rect (small.le.trans (min_le_right ..))
  by_contra no
  exact (not_lt_of_ge (bd _ (show x∈bad from ⟨⟨xc,xd⟩,no⟩))) (small.trans_le (min_le_left ..))
end EAC.ResultI.Weighted15.Shell16
end
