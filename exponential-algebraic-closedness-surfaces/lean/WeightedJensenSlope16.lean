module
public import Mathlib.Analysis.Complex.JensenFormula
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

def weight (c:ℂ)(r:ℝ)(z:ℂ):ℝ:=if z=c then log r else log (r * ‖c-z‖⁻¹)
def kernel (c:ℂ)(r:ℝ)(z:ℂ):ℝ:=if z∈closedBall c r then weight c r z else 0
def bank (f:ℂ→ℂ)(c:ℂ)(R:ℝ):Finset ℂ:=((divisor f (closedBall c R)).finiteSupport (isCompact_closedBall ..)).toFinset
def orderAt (f:ℂ→ℂ)(c:ℂ)(R:ℝ)(u:ℂ):ℤ:=divisor f (closedBall c R) u
def count (f:ℂ→ℂ)(c:ℂ)(R:ℝ):ℤ:=∑u∈bank f c R,orderAt f c R u

theorem jensen_bank (hr:0<r)(hrR:r≤R)(an:AnalyticOnNhd ℂ f (closedBall c R)):
    circleAverage (log ‖f ·‖) c r=∑u∈bank f c R,(orderAt f c R u:ℝ)*kernel c r u
      +log ‖meromorphicTrailingCoeffAt f c‖:=by
  let B:=bank f c R
  let U:=closedBall c r;let V:=closedBall c R
  have sub:U⊆V:=closedBall_subset_closedBall hrR
  have ah:AnalyticOnNhd ℂ f U:=an.mono sub
  have agree (u:ℂ)(h:u∈U):divisor f U u=divisor f V u:=by rw [ah.divisor_apply h,an.divisor_apply (sub h)]
  have sup(u:ℂ)(h:divisor f V u≠0):u∈B:=by simpa [B,bank,Function.mem_support] using h
  have j:=ah.meromorphicOn
  have eq:=MeromorphicOn.circleAverage_log_norm (f:=f) (c:=c) hr.ne' (by simpa [abs_of_pos hr] using j)
  rw [abs_of_pos hr] at eq
  have fs:(∑ᶠ u, (divisor f U u:ℝ)*log (r*‖c-u‖⁻¹))=∑u∈B,(divisor f U u:ℝ)*log (r*‖c-u‖⁻¹):=by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    have hz:divisor f U u≠0:=by intro e;apply hu;simp [e]
    have mem:u∈U:= (divisor f U).supportWithinDomain hz
    exact sup u (agree u mem ▸ hz)
  change circleAverage (log ‖f ·‖) c r=_;rw [eq,show ∑ᶠ u, (divisor f (closedBall c r) u:ℝ)*log (r*‖c-u‖⁻¹)=_ from fs]
  have split:∑u∈B,(orderAt f c R u:ℝ)*kernel c r u=
      (∑u∈B,(divisor f U u:ℝ)*log (r*‖c-u‖⁻¹)) + ∑u∈B,(if u=c then (divisor f U c:ℝ)*log r else 0):=by
    rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro u _
    by_cases e:u=c
    · subst u;have hc:c∈U:=mem_closedBall_self hr.le
      simp [kernel,weight,mem_closedBall_self hr.le,orderAt,←agree c hc,U,V]
    · by_cases m:u∈U
      · simp [kernel,weight,show u∈closedBall c r from m,e,orderAt,←agree u m,V]
      · simp [kernel,show u∉closedBall c r from m,e,(divisor f U).apply_eq_zero_of_notMem m]
  change _= (∑u∈B,(orderAt f c R u:ℝ)*kernel c r u)+_;rw [split]
  by_cases cc:c∈B
  · simp [cc,U]
  · have z:divisor f U c=0:=by
      by_contra ne;apply cc;exact sup c (agree c (mem_closedBall_self hr.le) ▸ ne)
    simp [cc,U] at z ⊢;simp [z]

theorem kernel_slope (hr:0<r)(hrR:r≤R)(u:ℂ):
    kernel c R u-kernel c r u≤log R-log r:=by
  have hR:=hr.trans_le hrR
  by_cases uc:u=c
  · subst u;simp [kernel,weight,mem_closedBall_self hr.le,mem_closedBall_self hR.le]
  have nz:‖c-u‖≠0:=by simpa using sub_ne_zero.mpr (Ne.symm uc)
  by_cases uR:u∈closedBall c R
  · by_cases ur:u∈closedBall c r
    · simp [kernel,weight,uc,uR,ur,Real.log_mul hR.ne' (inv_ne_zero nz),Real.log_mul hr.ne' (inv_ne_zero nz)] <;> ring_nf
    · have dist:r<‖c-u‖:=by simpa [mem_closedBall,dist_eq_norm',not_le] using ur
      simp [kernel,weight,uc,uR,ur,Real.log_mul hR.ne' (inv_ne_zero nz),Real.log_inv]
      linarith [Real.log_le_log hr dist.le]
  · have ur:u∉closedBall c r:=fun h=>uR (closedBall_subset_closedBall hrR h)
    simp [kernel,uR,ur];exact Real.log_le_log hr hrR
end EACJensen16
end
