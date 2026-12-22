module
public import StrictFirstAffinePrice16
public import ECCountTailPayment16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Function MeasureTheory Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Leaf16.First
theorem first_pitch_ratio {a:ℕ}(ap:0<a):Tendsto (fun t:ℂ=>depth t/lineScale a t) (𝓝[≠]0) (𝓝 0):=by
  have iv:Tendsto (fun t:ℂ=>‖t‖⁻¹) (𝓝[≠]0) atTop:=tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  simpa only [depth,lineScale,inv_pow] using (previous_pitch_separation iv ap (Nat.lt_succ_self a)).1
theorem simultaneous_pitches {a:ℕ}(ap:0<a){R ε η c:ℝ}(rp:0<R)(ep:0<ε)(yp:0<η)(cp:0<c):
    let ξ:=ε/8;let h:=η/8;∀ᶠt:ℂ in 𝓝[≠]0,t≠0 ∧‖t‖≤1 ∧‖t‖≤R ∧
      let r:=h/lineScale a t;let ρ:=ξ/depth t;let δ:=exp (-(c*lineScale a t))
      0<r ∧ r≤ρ ∧8*ρ≤R ∧8*ρ≤ε ∧8*r≤η*‖t‖^a ∧0≤δ ∧δ≤r:=by
  intro ξ h;have xp:0<ξ:=by dsimp [ξ];positivity
  have hp:0<h:=by dsimp [h];positivity
  obtain ⟨atop,dtop,_⟩:=time_separation ap 0
  have ratio:=first_pitch_ratio ap
  have logs:=pitch_tail_price depth (lineScale a) (j:=0) (k:=1) hp xp cp ratio dtop
  have tube:Tendsto (fun t:ℂ=>exp (-(c*lineScale a t))/(h/lineScale a t)) (𝓝[≠]0) (𝓝 0):=by
    simpa only [zero_mul,one_mul,zero_add] using logs
  have small:Tendsto (fun t:ℂ=>(h/ξ)*(depth t/lineScale a t)) (𝓝[≠]0) (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=h/ξ)).mul ratio
  filter_upwards [dtop.eventually_gt_atTop 0,atop.eventually_gt_atTop (max 1 (8*ξ/R)),tube.eventually (eventually_lt_nhds zero_lt_one),
    small.eventually (eventually_lt_nhds zero_lt_one),self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (lt_min rp zero_lt_one))] with t d old tube step nz size
  have pos:0<depth t:=zero_lt_one.trans ((le_max_left ..).trans_lt old)
  have sz:‖t‖<min R 1:=by simpa using size
  refine ⟨nz,sz.le.trans (min_le_right ..),sz.le.trans (min_le_left ..),div_pos hp d,?_,?_,?_,?_,(exp_pos _).le,?_⟩
  · apply (div_le_div_iff₀ d pos).mpr;apply le_of_lt;field_simp at step;linarith
  · have lm:8*ξ/R<depth t:=(le_max_right ..).trans_lt old;field_simp at lm ⊢;linarith
  · change 8*(ε/8/depth t)≤ε;rw [mul_div_assoc',show 8*(ε/8)=ε by ring];exact div_le_self ep.le ((le_max_left ..).trans old.le)
  · unfold lineScale;dsimp only [h];rw [div_inv_eq_mul];ring_nf;exact le_rfl
  · exact ((div_lt_iff₀ (div_pos hp d)).mp tube).le.trans (le_of_eq (one_mul _))
end EAC.ResultI.Weighted15.Divisor16
end
