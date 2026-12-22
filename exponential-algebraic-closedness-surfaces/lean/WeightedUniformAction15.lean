module
public import WeightedResidualAction15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n r e:ℕ}

theorem cycleCoeff_sub (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1)) (π:Vec n→Vec e)
    (p q:Fin e→MvPolynomial (Fin n) ℂ) (f h:Vec n→ℂ) (fc:Continuous f) (hc:Continuous h) (fs:HasCompactSupport f) (hs:HasCompactSupport h):
    cycleCoeff S π p q (fun y=>f y-h y)=cycleCoeff S π p q f-cycleCoeff S π p q h:=by
  unfold cycleCoeff;rw [←integral_sub (coeffForm_integrable S pr up π _ _ _ fc fs) (coeffForm_integrable S pr up π _ _ _ hc hs)]
  apply integral_congr_ae;apply ae_of_all;intro u;by_cases t:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos t,coeffForm,sub_mul,Finset.sum_sub_distrib]
  · simp [frameTrace,t]

theorem leviAction_test_sub (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1)) (π:Vec n→Vec ((r+1)+1))
    (p q:Fin r→MvPolynomial (Fin n) ℂ) {f h G H:Vec n→ℂ} (fs:Smooth f) (hs:Smooth h) (gs:Smooth G) (ps:Smooth H) (pc:HasCompactSupport H):
    leviAction S π p q (fun y=>f y-h y) H G=leviAction S π p q f H G-leviAction S π p q h H G:=by
  unfold leviAction;simp only [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro l _;apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro i _
  rw [←cycleCoeff_sub S pr up π _ _ _ _ (((leviCoeff_smooth i j ps).mul fs).mul (leviCoeff_smooth k l gs)).continuous (((leviCoeff_smooth i j ps).mul hs).mul (leviCoeff_smooth k l gs)).continuous (leviCoeff_compact i j pc |>.mul_right.mul_right) (leviCoeff_compact i j pc |>.mul_right.mul_right)]
  apply congrArg _;funext y;ring

theorem leviAction_symm (S:Set (Vec n)) (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→MvPolynomial (Fin n) ℂ) (f H G:Vec n→ℂ):
    leviAction S π p q f H G=leviAction S π p q f G H:=by
  let F:=fun l j k i=>cycleCoeff S π (doubleBank i k p) (doubleBank j l q) (fun y=>leviCoeff i j H y*f y*leviCoeff k l G y)
  change (∑l,∑j,∑k,∑i,F l j k i)=_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro l _;apply Finset.sum_congr rfl;intro j _
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro i _
  dsimp [F];rw [cycleCoeff_flip S π i k p,cycleCoeff_flip_bar S π j l q,neg_neg]
  apply congrArg _;funext y;ring

namespace Fan
variable {I:Type*} [Fintype I] [Nonempty I]

/-- The test action is Lipschitz in one potential in sup norm, uniformly in
the smoothing width of the other potential, globally across all singular strata. -/
theorem residual_uniform (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (p q:Fin r→MvPolynomial (Fin n) ℂ) (f:Vec n→ℂ) (fs:Smooth f) (fc:HasCompactSupport f) (A:I→Vec n→L[ℂ]ℂ):
    ∃C:ℝ,0≤C ∧ ∀(π:Vec n→Vec ((r+1)+1)) (T:Vec n→ℂ),Smooth T→∀M:ℝ,0≤M→(∀x,‖T x‖≤M)→∀ε:ℝ,0<ε→‖leviAction S π p q T f (wall A ε)‖≤M*C:=by
  let K:=fun i j=>tsupport (leviCoeff i j f)
  have kc (i j):IsCompact (K i j):=leviCoeff_compact i j fc
  choose R rr using fun i j=>(kc i j).exists_bound_of_continuousOn (leviCoeff_smooth i j fs).continuous.continuousOn
  choose C cn cb using fun (i j:Fin n) (a b:I)=>wall_residual_bound S pr up A a b i j p q (K i j) (kc _ _)
  let U:=fun i j a b=>max 0 (R i j)/4*C i j a b
  refine ⟨∑j,∑i,∑a,∑b,U i j a b,?_ ,fun π T ts M mn bound ε ep=>?_⟩
  · apply Finset.sum_nonneg;intro j _;apply Finset.sum_nonneg;intro i _;apply Finset.sum_nonneg;intro a _;apply Finset.sum_nonneg;intro b _;exact mul_nonneg (by positivity:0≤max 0 (R i j)/4) (cn i j a b)
  rw [action_residual_sum S pr up π p q _ _ ts fs fc A ep]
  let V:=fun i j a b=>cycleCoeff S π (residualBank (A a-A b) i p) (residualBank (A a-A b) j q) (fun y=>residualFactor T f i j y*(pairWeight (imaginary A) ε y a b:ℂ))
  have bd i j a b:‖V i j a b‖≤M*U i j a b:=by
    have m:0≤max 0 (R i j)*M/4:=by positivity
    have bound' (y) (hy:y∈K i j):‖residualFactor T f i j y‖≤max 0 (R i j)*M/4:=by
      simp only [residualFactor,norm_div,norm_mul,show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
      gcongr;exact (rr i j _ hy).trans (le_max_right ..);exact bound _
    apply (cb i j a b π ε ep _ _ m bound' (fun y hy=>by simp [residualFactor,image_eq_zero_of_notMem_tsupport hy])).trans
    dsimp [U];exact le_of_eq (by ring)
  simp only [Finset.mul_sum]
  apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro j _
  apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro i _
  apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro a _
  apply (norm_sum_le ..).trans;exact Finset.sum_le_sum fun b _=>bd i j a b
end Fan
end EAC.ResultI.Weighted15
end
