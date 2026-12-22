module
public import WeightedTestedDivisor16
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
def hinge (y:ℝ):ℝ:=y*smoothTransition y
theorem hinge_sm {k:ℕ∞}:ContDiff ℝ k hinge:=contDiff_id.mul smoothTransition.contDiff
theorem hinge_low {y:ℝ}(h:y≤0):hinge y=0:=by simp [hinge,smoothTransition.zero_of_nonpos h]
theorem hinge_high {y:ℝ}(h:1≤y):hinge y=y:=by simp [hinge,smoothTransition.one_of_one_le h]
theorem hinge_close (y:ℝ):|hinge y-max 0 y|≤1:=by
  rcases le_or_gt y 0 with lo|lo
  · simp [hinge_low lo,max_eq_left lo]
  rcases le_or_gt 1 y with hi|hi
  · simp [hinge_high hi,max_eq_right lo.le]
  rw [max_eq_right lo.le,abs_of_nonpos (sub_nonpos.mpr (by exact (mul_le_mul_of_nonneg_left (smoothTransition.le_one y) lo.le).trans_eq (mul_one y)))]
  have n:0≤hinge y:=mul_nonneg lo.le (smoothTransition.nonneg _);linarith
theorem hinge_low_deriv {y:ℝ}(h:y<0):deriv hinge y=0:=by
  have e:hinge =ᶠ[𝓝 y] (fun _=>0):=(eventually_lt_nhds h).mono (fun _ a=>hinge_low a.le)
  rw [e.deriv_eq];simp
theorem hinge_high_deriv {y:ℝ}(h:1<y):deriv hinge y=1:=by
  have e:hinge =ᶠ[𝓝 y] id:=(eventually_gt_nhds h).mono (fun _ a=>hinge_high a.le)
  rw [e.deriv_eq];simp
theorem hinge_slope_bound:∃K:ℝ,1≤K ∧ ∀y,|1-deriv hinge y|≤K:=by
  have cc:Continuous (fun y=>|1-deriv hinge y|):=(continuous_const.sub (hinge_sm (k:=1)).continuous_deriv_one).abs
  obtain ⟨M,m⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image cc.continuousOn
  refine ⟨max 1 M,le_max_left ..,fun y=>?_⟩
  rcases lt_or_ge y 0 with l|l
  · simp [hinge_low_deriv l]
  rcases le_or_gt y 1 with h|h
  · exact (m (Set.mem_image_of_mem _ ⟨l,h⟩)).trans (le_max_right ..)
  · rw [hinge_high_deriv h,sub_self,abs_zero];exact zero_le_one.trans (le_max_left ..)
def cutPotential (a:ℝ)(f:ℂ→ℂ)(z:ℂ):ℝ:=a + hinge (log (max (exp (a-1)) ‖f z‖)-a)
def hardPotential (a:ℝ)(f:ℂ→ℂ)(z:ℂ):ℝ:=if f z=0 then a else max a (log ‖f z‖)
theorem cut_close (a:ℝ)(f:ℂ→ℂ)(z:ℂ):|cutPotential a f z-hardPotential a f z|≤1:=by
  by_cases pos:exp (a-1)≤‖f z‖
  · have nz:f z≠0:=norm_pos_iff.mp ((exp_pos _).trans_le pos)
    rw [cutPotential,hardPotential,if_neg nz,max_eq_right pos]
    have e:max a (log ‖f z‖)=a+max 0 (log ‖f z‖-a):=by rw [add_max,add_zero];congr 1;ring
    rw [e,add_sub_add_left_eq_sub];apply hinge_close
  · have l:‖f z‖≤exp (a-1):=(not_le.mp pos).le
    rw [cutPotential,max_eq_left l,log_exp,hinge_low (by linarith),add_zero,hardPotential]
    split
    · simp
    next nz=>
      have ll:log ‖f z‖≤a-1:=log_le_iff_le_exp (norm_pos_iff.mpr nz) |>.mpr l
      rw [max_eq_left (by linarith)];simp
end EAC.ResultI.Weighted15.Divisor16
end
