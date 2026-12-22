module
public import ECCountSourceOnDisc16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Matrix Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 StrictCone Freeze15
open EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
structure PriorMark (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n) where
  cut:Polynomial (OldRing q A)
  live:cut≠0
  form:Presentation n k
  read:∀(φ:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(t:ℂ),Fits A φ x→cut.eval₂ φ.toRingHom t=ambientRead A form t x
namespace PriorMark
variable {A:Rows k n}{I:Type}[Fintype I][Nonempty I]
def product (M:I→PriorMark q A):PriorMark q A where
  cut:=∏i,(M i).cut
  live:=Finset.prod_ne_zero_iff.mpr fun i _=>(M i).live
  form:=∏i,(M i).form
  read:=by
    intro φ x t ft
    unfold ambientRead
    rw [Polynomial.eval₂_finsetProd,Polynomial.eval₂_finsetProd]
    exact Finset.prod_congr rfl fun i _=>(M i).read _ _ _ ft
theorem factor_bounds (M:I→PriorMark q A)(w:WeightedContact V)(v:Vec 2)(vi:v∈w.O)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃c≥0,∃r>0,∀t∈ball (0:ℂ) r,t≠0→∀x∈ball v r,∀i,
      ‖fixedMark w A (product M).form t x‖≤‖fixedMark w A (M i).form t x‖*exp (c*scale w.a (t,x)):=by
  classical
  let m(i:I):Presentation n k:=∏j∈Finset.univ.erase i,(M j).form
  choose C cp r rp ok using fun i=>ambient_neighborhood w v vi A ord (m i)
  let r0:=Finset.univ.inf' Finset.univ_nonempty r
  have r0p:0<r0:=by simpa only [r0,Finset.lt_inf'_iff,Finset.mem_univ,true_implies] using rp
  refine ⟨∑i,C i,Finset.sum_nonneg (fun i _=>cp i),r0,r0p,?_⟩
  intro t ht nt x hx i
  have le:r0≤r i:=Finset.inf'_le r (Finset.mem_univ i)
  have up:‖fixedMark w A (m i) t x‖≤exp (C i*scale w.a (t,x)) :=(ok i t (ball_subset_ball le ht) nt x (ball_subset_ball le hx)).2.1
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
