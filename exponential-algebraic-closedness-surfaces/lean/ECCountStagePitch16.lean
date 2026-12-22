module
public import ECCountTailPayment16
@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
/-- Both rate separations, over an arbitrary punctured-clock approach. -/
theorem previous_pitch_separation {ι:Type*}{l:Filter ι}{X:ι→ℝ}(top:Tendsto X l atTop){a b:ℕ}(ap:0<a)(gap:a<b):
    Tendsto (fun t=>(1+log (X t))/(X t)^a) l (𝓝 0) ∧
      Tendsto (fun t=>(X t)^a/(X t)^b) l (𝓝 0) ∧
      Tendsto (fun t=>(X t)^a) l atTop ∧ Tendsto (fun t=>(X t)^b) l atTop:=by
  have sa:=(tendsto_pow_atTop (α:=ℝ) ap.ne').comp top
  have sb:=(tendsto_pow_atTop (α:=ℝ) (ap.trans gap).ne').comp top
  have lg: Tendsto (fun t=>log (X t)/(X t)^a) l (𝓝 0):=by
    simpa only [Function.comp_def,Real.rpow_natCast] using ((isLittleO_log_rpow_atTop (show 0<(a:ℝ) by exact_mod_cast ap)).tendsto_div_nhds_zero.comp top)
  refine ⟨?_,?_,sa,sb⟩
  · simpa only [one_div,zero_add,add_div,Pi.inv_apply,Function.comp_apply] using sa.inv_tendsto_atTop.add lg
  · obtain ⟨d,db⟩:=Nat.exists_eq_add_of_lt gap
    have dd:=((tendsto_pow_atTop (α:=ℝ) (Nat.succ_ne_zero d)).comp top).inv_tendsto_atTop
    apply dd.congr'
    filter_upwards [top.eventually_gt_atTop 0] with t pos
    have eq:b=a+(d+1):=by omega
    change ((X t)^(d+1))⁻¹=(X t)^a/(X t)^b
    rw [eq,pow_add];field_simp <;> simp only [pow_add,pow_one] <;> ring
end EAC.ResultI.Weighted15.Divisor16
end
