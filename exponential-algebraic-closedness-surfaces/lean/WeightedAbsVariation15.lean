module
public import WeightedMixedVariation15
public import WeightedAbsLevi15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n r:ℕ}

theorem compact_test_sub {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→Normal14.BP n) (f h H G:Vec n→ℂ)
    (fc:Continuous f) (hc:Continuous h) (fh:HasCompactSupport f) (hh:HasCompactSupport h) (hs:Smooth H) (gs:Smooth G):
    leviAction S π p q f H G-leviAction S π p q h H G=leviAction S π p q (fun y=>f y-h y) H G:=by
  unfold leviAction;simp only [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun i _=>?_
  rw [←cycleCoeff_sub S pr up π _ _ (fun y=>leviCoeff i j H y*f y*leviCoeff k l G y) (fun y=>leviCoeff i j H y*h y*leviCoeff k l G y) (((leviCoeff_smooth i j hs).continuous.mul fc).mul (leviCoeff_smooth k l gs).continuous) (((leviCoeff_smooth i j hs).continuous.mul hc).mul (leviCoeff_smooth k l gs).continuous) fh.mul_left.mul_right hh.mul_left.mul_right]
  apply congrArg _;funext y;ring

def timeAbs (y:Vec (n+1)):ℂ:=(|timeIm y|:ℝ)
theorem timeAbs_cont:Continuous (timeAbs (n:=n)):=Complex.continuous_ofReal.comp (timeIm.continuous.abs)

namespace Fan
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
theorem abs_test_approximation {S:Set (Vec (n+1))} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec (n+1)→Vec ((r+1)+1)) (cl:CycleClosed S π) (p q:Fin r→Normal14.BP (n+1))
    (A:I→Vec (n+1)→L[ℂ]ℂ) (B:J→Vec (n+1)→L[ℂ]ℂ) (h:Vec (n+1)→ℂ) (hc:Continuous h) (hh:HasCompactSupport h):
    ∃C:ℝ,0≤C ∧ ∀a b w:ℝ,0<a→a≤1→0<b→b≤1→0<w→
      ‖leviAction S π p q (fun y=>absWall w y*h y) (wall A a) (wall B b)-
       leviAction S π p q (fun y=>timeAbs y*h y) (wall A a) (wall B b)‖≤w*C:=by
  obtain ⟨D,dn,bd⟩:=mixed_uniform_variation pr up π cl p q A B (tsupport h) hh
  obtain ⟨M,ub⟩:=hh.exists_bound_of_continuousOn hc.continuousOn
  let T:=max 0 M
  have tn:0≤T:=le_max_left .. 
  have us (y):‖h y‖≤T:=by
    by_cases yes:y∈tsupport h
    · exact (ub _ yes).trans (le_max_right ..)
    · rw [image_eq_zero_of_notMem_tsupport yes,norm_zero];exact tn
  refine ⟨2*T*D,by positivity,?_⟩;intro a b w ap a1 bp b1 wp
  have er (y:Vec (n+1)):‖absWall w y-timeAbs y‖≤2*w:=by
    change ‖((absApprox w (timeIm y):ℝ):ℂ)-((|timeIm y|:ℝ):ℂ)‖≤_;rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact absApprox_error wp _
  rw [compact_test_sub pr up π p q (fun y=>absWall w y*h y) (fun y=>timeAbs y*h y) (wall A a) (wall B b) ((absWall_smooth w).continuous.mul hc) (timeAbs_cont.mul hc) hh.mul_left hh.mul_left (wall_smooth ..) (wall_smooth ..)]
  refine (bd a b ap a1 bp b1 _ (((absWall_smooth w).continuous.mul hc).sub (timeAbs_cont.mul hc)) (2*w*T) (by positivity) (fun y=>?_) (fun y no=>by simp [image_eq_zero_of_notMem_tsupport no])).trans_eq (by ring)
  change ‖absWall w y*h y-timeAbs y*h y‖≤_;rw [←sub_mul,norm_mul];exact mul_le_mul (er y) (us y) (norm_nonneg _) (by positivity)
end Fan
end EAC.ResultI.Weighted15
end
