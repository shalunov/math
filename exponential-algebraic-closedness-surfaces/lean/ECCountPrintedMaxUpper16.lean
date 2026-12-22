module
public import StrictUniformMarkRadius16
public import ECCountPrintedClockDeficit16
public import StrictResidualDiscMass16
public import ECCountDeficitZero16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem printed_max_upper (w:WeightedContact V)(v:Vec 2)(vi:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):∃r>0,
    ∀(P:LaurentOver (baseRing q A) b)(C:Rows b n),
    ∃c≥0,∀t∈ball (0:ℂ) r,t≠0→∀z∈ball v r,∀H:ℝ,(∀i∈P.coeff.support,(lin i (addMap C (restored w t z))).re≤H)→
       ‖physicalCut A C P (graph (restored w t z))‖≤P.coeff.support.card*exp (c*scale w.a (t,z)+H):=by
  obtain ⟨r,rp,bound⟩:=uniform_mark_radius w v vi A ord
  refine ⟨r,rp,?_⟩;intro P C
  let coeff(a:Row b):EACJensen16.OldGrowth.Presentation n k:=Polynomial.C (MvPolynomial.rename Sum.inl (slotPoly A (P.coeff a)))
  have rd(a:Row b)(t:ℂ)(x:Vec n):ambientRead A (coeff a) t x=MvPolynomial.eval (joint A (graph x)) (slotPoly A (P.coeff a)):=by
    rw [ambientRead,show coeff a=_ from rfl,Polynomial.eval₂_C,MvPolynomial.eval_rename]
    have e:((signals (graph x)∘labels A)∘Sum.inl)=joint A (graph x):=by funext j;cases j <;> rfl
    rw [e]
  choose d pos good using fun a:↥P.coeff.support=>bound (coeff a.val)
  refine ⟨∑a,d a,Finset.sum_nonneg (fun a _=>pos a),?_⟩;intro t ht nt z hz H cap
  unfold physicalCut
  apply (norm_sum_le ..).trans
  calc
    _≤∑_i∈P.coeff.support,exp ((∑a,d a)*scale w.a (t,z)+H):=by
      apply Finset.sum_le_sum;intro i hi
      rw [←rd i t,show (monMap C (graph (restored w t z)).2)=expo (addMap C (restored w t z)) from by funext i;exact chi_expo ..,chi_expo,norm_mul,Complex.norm_exp,exp_add]
      apply mul_le_mul ((good ⟨i,hi⟩ t ht nt z hz).2.1.trans ?_) (exp_le_exp.mpr (cap i hi)) (exp_pos _).le (exp_pos _).le
      apply exp_le_exp.mpr;apply mul_le_mul_of_nonneg_right _ (by dsimp [scale];positivity)
      exact Finset.single_le_sum (f:=d) (fun a _=>pos a) (Finset.mem_univ _)
    _=_:=by simp
end EAC.ResultI.Weighted15.Block16
end

