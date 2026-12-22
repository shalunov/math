module
public import StrictUniformMarkRadius16
public import StrictResidualDiscMass16
public import ECCountDeficitZero16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_max_upper (w:WeightedContact V)(v:Vec 2)(vi:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):∃r>0,
    ∀(B:DifferentialLeaf (OldRing q A))(P:LaurentRing (T B.L) b)(C:Rows b n)(D:ResidualPresentation A B P),
    ∃c≥0,∀t∈ball (0:ℂ) r,t≠0→∀z∈ball v r,∀H:ℝ,(∀i∈P.coeff.support,(lin i (addMap C (restored w t z))).re≤H)→
       ‖D.atPoint C t (restored w t z)‖≤P.coeff.support.card*exp (c*scale w.a (t,z)+H):=by
  obtain ⟨r,rp,bound⟩:=uniform_mark_radius w v vi A ord
  refine ⟨r,rp,?_⟩;intro B P C D
  choose d pos good using fun a:↥P.coeff.support=>bound (D.coeff a.val)
  refine ⟨∑a,d a,Finset.sum_nonneg (fun a _=>pos a),?_⟩;intro t ht nt z hz H cap
  apply (norm_sum_le ..).trans
  calc
    _≤∑_i∈P.coeff.support,exp ((∑a,d a)*scale w.a (t,z)+H):=by
      apply Finset.sum_le_sum;intro i hi
      rw [norm_mul,Complex.norm_exp,exp_add]
      apply mul_le_mul ((good ⟨i,hi⟩ t ht nt z hz).2.1.trans ?_) (exp_le_exp.mpr (cap i hi)) (exp_pos _).le (exp_pos _).le
      apply exp_le_exp.mpr;apply mul_le_mul_of_nonneg_right _ (by dsimp [scale];positivity)
      exact Finset.single_le_sum (f:=d) (fun a _=>pos a) (Finset.mem_univ _)
    _=_:=by simp
end EAC.ResultI.Weighted15.Block16
end
