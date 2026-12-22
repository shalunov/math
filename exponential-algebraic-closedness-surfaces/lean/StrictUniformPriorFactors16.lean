module
public import ECCountPriorProduct16
public import StrictUniformMarkRadius16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Matrix Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 StrictCone Freeze15
open EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
namespace PriorMark
variable {A:Rows k n}{I:Type}[Fintype I][Nonempty I]
theorem uniform_factors (w:WeightedContact V)(v:Vec 2)(vi:v∈w.O)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃r>0,∀M:I→PriorMark q A,∃c≥0,∀t∈ball (0:ℂ) r,t≠0→∀x∈ball v r,∀i,
      ‖fixedMark w A (product M).form t x‖≤‖fixedMark w A (M i).form t x‖*exp (c*scale w.a (t,x)):=by
  classical
  obtain ⟨r0,r0p,bd⟩:=uniform_mark_radius w v vi A ord
  refine ⟨r0,r0p,?_⟩;intro M
  let m(i:I):Presentation n k:=∏j∈Finset.univ.erase i,(M j).form
  choose C cp ok using fun i=>bd (m i)
  refine ⟨∑i,C i,Finset.sum_nonneg (fun i _=>cp i),?_⟩
  intro t ht nt x hx i
  have up:‖fixedMark w A (m i) t x‖≤exp (C i*scale w.a (t,x)) :=(ok i t ht nt x hx).2.1
  have ci:C i≤∑j,C j:=Finset.single_le_sum (fun j _=>cp j) (Finset.mem_univ i)
  have sa:0≤scale w.a (t,x):=by unfold scale;positivity
  have fac:(product M).form=(M i).form*m i:=(Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have eq:fixedMark w A (product M).form t x=fixedMark w A (M i).form t x*fixedMark w A (m i) t x:=by
    rw [fac];exact Polynomial.eval₂_mul _ _
  rw [eq,norm_mul]
  exact mul_le_mul_of_nonneg_left (up.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ci sa))) (norm_nonneg _)
end PriorMark
end EAC.ResultI.Weighted15.Block16
end


