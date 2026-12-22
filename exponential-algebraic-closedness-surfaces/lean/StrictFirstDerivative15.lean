module
public import StrictOscillation15
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Interval
namespace EAC.ResultI.Phase15
/-- Quantitative first derivative test for a C² phase with monotone first derivative.
The bound is independent of interval length and applies on both signs/monotonicities. -/
theorem first_derivative_test (f:ℝ→ℝ) {U a b rate:ℝ} (ua:U<a) (ab:a≤b) (pos:0<rate)
    (smooth:∀x∈Ioi U,ContDiffAt ℝ 2 f x)
    (mono:MonotoneOn (deriv f) (Ioi U) ∨ AntitoneOn (deriv f) (Ioi U))
    (low:∀x∈Icc a b,rate≤|deriv f x|):
    ‖∫x in a..b,wave f x‖≤4/rate := by
  let g:=deriv f
  let w (x:ℝ):=(g x)⁻¹
  let w' (x:ℝ):= -(deriv g x)/(g x)^2
  have mem (x) (hx:x∈uIcc a b):x∈Ioi U:=lt_of_lt_of_le ua (uIcc_of_le ab ▸ hx).1
  have sg (x) (hx:x∈uIcc a b):ContDiffAt ℝ 1 g x:=(smooth x (mem x hx)).derivWithin (by norm_num)
  have cg (x) (hx:x∈uIcc a b):ContinuousAt (deriv g) x:=((sg x hx).derivWithin (m:=0) (by norm_num)).continuousAt
  have nz (x) (hx:x∈uIcc a b):g x≠0:=by apply abs_pos.mp;exact pos.trans_le (low x (uIcc_of_le ab ▸ hx))
  have dw (x) (hx:x∈uIcc a b):HasDerivAt w (w' x) x:=((sg x hx).differentiableAt (by norm_num)).hasDerivAt.inv (nz x hx)
  have iw:IntervalIntegrable w' volume a b:=ContinuousOn.intervalIntegrable (fun x hx=>
    ((cg x hx).neg.div ((sg x hx).continuousAt.pow 2) (pow_ne_zero _ (nz _ hx))).continuousWithinAt)
  have ig:IntervalIntegrable g volume a b:=ContinuousOn.intervalIntegrable (fun x hx=>(sg x hx).continuousAt.continuousWithinAt)
  have inv (x) (hx:x∈uIcc a b):w x*g x=1:=inv_mul_cancel₀ (nz _ hx)
  have sign:(∀x∈uIcc a b,0≤w' x)∨(∀x∈uIcc a b,w' x≤0):=by
    rcases mono with inc|dec
    · right;intro x hx
      have nn:=inc.derivWithin_nonneg (x:=x)
      rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (mem x hx))] at nn
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nn) (sq_nonneg _)
    · left;intro x hx
      have nn:=dec.derivWithin_nonpos (x:=x)
      rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (mem x hx))] at nn
      exact div_nonneg (neg_nonneg.mpr nn) (sq_nonneg _)
  have bd:=oscillation_bound ab f g w w' (fun x hx=>(smooth x (mem x hx)).differentiableAt (by norm_num)|>.hasDerivAt) dw inv iw ig
  have var:=monotone_variation w w' dw iw sign
  have wb (x) (hx:x∈Icc a b):|w x|≤1/rate:=by
    change |(g x)⁻¹|≤1/rate
    rw [abs_inv,one_div]
    exact (inv_le_inv₀ (pos.trans_le (low x hx)) pos).mpr (low x hx)
  rw [show 4/rate=(1/rate+1/rate)+(1/rate+1/rate) by ring]
  linarith [wb a ⟨le_rfl,ab⟩,wb b ⟨ab,le_rfl⟩]
end EAC.ResultI.Phase15
end
