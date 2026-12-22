module
public import StrictShellSections16
public import StrictShellLog16
public import WeightedCylinderFrame15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
def timeReal (x:Vec (n+1)):ℝ:=(x 0).re
def goodCylinder (n:ℕ):Set (Vec (n+1)):={x|tailVec x≠0 ∧ timeIm x≠0}
theorem good_open:IsOpen (goodCylinder n):=by
  have c:Continuous (tailVec (n:=n)):=continuous_iff_continuousAt.mpr fun x=>(tail_analytic x).continuousAt
  exact (isOpen_ne_fun c continuous_const).inter (isOpen_ne_fun timeIm.continuous continuous_const)
/-- Compact shell in the genuine cylinder: y=log|Im t|−s is bounded on
both sides here, so both the perturbed origin and the real wall are avoided. -/
theorem cylinder_shell (s:Vec n→ℝ)
    (ann:∀I:Set ℝ,IsCompact I→∃K:Set (Vec n),IsCompact K ∧ (∀z∈K,z≠0) ∧ ∀z≠0,s z∈I→z∈K)
    {I J Y:Set ℝ}(ic:IsCompact I)(jc:IsCompact J)(yc:IsCompact Y):
    ∃K:Set (Vec (n+1)),IsCompact K ∧ K⊆goodCylinder n ∧
      ∀x∈goodCylinder n,s (tailVec x)∈I→timeReal x∈J→logLinear timeIm x-s (tailVec x)∈Y→x∈K:=by
  obtain ⟨Z,zc,zn,zcover⟩:=ann I ic
  let im:=fun r:ℝ×ℝ=>Real.exp (r.1+r.2)
  let P:=im '' (I×ˢY)
  have pc:IsCompact P:=(ic.prod yc).image (Real.continuous_exp.comp (continuous_fst.add continuous_snd))
  let Q:=P∪Neg.neg '' P
  have qc:IsCompact Q:=pc.union (pc.image continuous_neg)
  have nozero (u:ℝ)(hu:u∈Q):u≠0:=by
    rcases hu with ⟨r,_,rfl⟩|⟨v,⟨r,_,rfl⟩,rfl⟩
    · exact (Real.exp_pos _).ne'
    · exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  let E:=fun r:(ℝ×ℝ)×Vec n=>timePair (⟨r.1.1,r.1.2⟩:ℂ) r.2
  have ec:Continuous E:=by
    apply continuous_pi;intro i;refine Fin.cases ?_ (fun j=>?_) i
    · exact Complex.equivRealProdCLM.symm.continuous.comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  refine ⟨E '' ((J×ˢQ)×ˢZ),((jc.prod qc).prod zc).image ec,?_,?_⟩
  · rintro _ ⟨⟨⟨b,r⟩,z⟩,h,rfl⟩;exact ⟨zn _ h.2,nozero _ h.1.2⟩
  · intro x hx xi xj xy
    have iy:|timeIm x|∈P:=by
      refine ⟨(s (tailVec x),logLinear timeIm x-s (tailVec x)),⟨xi,xy⟩,?_⟩
      change Real.exp (s (tailVec x)+(Real.log (timeIm x)-s (tailVec x)))=_
      rw [show s (tailVec x)+(Real.log (timeIm x)-s (tailVec x)) = Real.log (timeIm x) by ring,←Real.log_abs,Real.exp_log (abs_pos.mpr hx.2)]
    have qq:timeIm x∈Q:=by
      rcases le_total 0 (timeIm x) with h|h
      · exact Or.inl ((abs_of_nonneg h) ▸ iy)
      · exact Or.inr ⟨_,iy,by rw [abs_of_nonpos h,neg_neg]⟩
    refine ⟨((timeReal x,timeIm x),tailVec x),⟨⟨xj,qq⟩,zcover _ hx.1 xi⟩,?_⟩
    funext i;refine Fin.cases ?_ (fun j=>rfl) i;rfl
end EAC.ResultI.Weighted15.Shell16
end
