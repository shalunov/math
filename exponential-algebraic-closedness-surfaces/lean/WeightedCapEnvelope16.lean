module
public import WeightedPhysicalCutJets16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem cap_envelope {D L H ε:ℝ}(dp:0<D)(ep:0≤ε)(hH:|H|≤L){y:ℂ}
    (up:‖y‖≤exp (D*(H+ε))):
    |cap (-L*D) y/D-H|≤2*L+ε+D⁻¹ ∧
    (exp (D*(H-ε))≤‖y‖→|cap (-L*D) y/D-H|≤ε+D⁻¹):=by
  let a:=-L*D;let u:=hardPotential a id y
  have hu:u≤D*(H+ε):=by
    have l:=abs_le.mp hH
    by_cases nz:y=0
    · simp [u,hardPotential,nz,a];nlinarith [mul_nonneg dp.le (show 0≤H+L+ε by linarith)]
    · change (if id y=0 then a else max a (log ‖id y‖))≤_
      simp only [id_eq,if_neg nz];apply max_le
      · unfold a;nlinarith [mul_nonneg dp.le (show 0≤H+L+ε by linarith)]
      · exact (log_le_iff_le_exp (norm_pos_iff.mpr nz)).mpr up
  have hl:a≤u:=by unfold u hardPotential;split <;> first | rfl | exact le_max_left .. 
  have err:|cap a y/D-u/D|≤D⁻¹:=by
    rw [←sub_div,abs_div,abs_of_pos dp,inv_eq_one_div]
    exact div_le_div_of_nonneg_right (cut_close a id y) dp.le
  have both:∀K:ℝ,0≤K→D*(H-K)≤u→|cap a y/D-H|≤K+ε+D⁻¹:=by
    intro K kp low;obtain ⟨ea,eb⟩:=abs_le.mp err
    have ua:H-K≤u/D:=(le_div_iff₀ dp).mpr (by linarith [mul_comm D (H-K)])
    have ub:u/D≤H+ε:=(div_le_iff₀ dp).mpr (by linarith [mul_comm D (H+ε)])
    apply abs_le.mpr;constructor <;> linarith
  have hl':D*(H-2*L)≤u:=by apply le_trans _ hl;unfold a;nlinarith [mul_nonneg dp.le (sub_nonneg.mpr ((le_abs_self _).trans hH))]
  refine ⟨both _ (by linarith [abs_nonneg H]) hl',?_⟩
  intro low
  have nz:y≠0:=norm_pos_iff.mp ((exp_pos _).trans_le low)
  have lower:D*(H-ε)≤u:=by
    refine ((le_log_iff_exp_le (norm_pos_iff.mpr nz)).mpr low).trans ?_
    simp [u,hardPotential,nz]
  have ua:H-ε≤u/D:=(le_div_iff₀ dp).mpr (by linarith [mul_comm D (H-ε)])
  have ub:u/D≤H+ε:=(div_le_iff₀ dp).mpr (by linarith [mul_comm D (H+ε)])
  obtain ⟨ea,eb⟩:=abs_le.mp err
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end EAC.ResultI.Weighted15.Divisor16
end
