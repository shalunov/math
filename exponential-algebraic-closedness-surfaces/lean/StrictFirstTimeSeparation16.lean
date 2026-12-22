module
public import StrictFirstClockCollar16
public import ECCountStagePitch16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real
namespace EAC.ResultI.Weighted15.Leaf16.First
def depth (t:ℂ):ℝ:=1+log ‖t‖⁻¹
def lineScale (a:ℕ)(t:ℂ):ℝ:=(‖t‖^a)⁻¹
theorem time_separation {a:ℕ}(ap:0<a)(K:ℝ):Tendsto depth (𝓝[≠] (0:ℂ)) atTop ∧ Tendsto (lineScale a) (𝓝[≠] (0:ℂ)) atTop ∧
    ∀ᶠt:ℂ in 𝓝[≠] 0,t≠0 ∧ ‖t‖≤1 ∧K*depth t≤lineScale a t:=by
  have iv:Tendsto (fun t:ℂ=>‖t‖⁻¹) (𝓝[≠] 0) atTop:=tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have lg:=tendsto_log_atTop.comp iv
  have rate:=Divisor16.previous_pitch_separation iv ap (Nat.lt_succ_self a)
  have td:Tendsto depth (𝓝[≠] (0:ℂ)) atTop:=by
    apply tendsto_atTop_mono (f:=fun t:ℂ=>log ‖t‖⁻¹) _ lg;intro t;dsimp [depth];linarith
  have sc:Tendsto (lineScale a) (𝓝[≠] (0:ℂ)) atTop:=by change Tendsto (fun t:ℂ=>(‖t‖^a)⁻¹) _ _;simpa only [inv_pow] using rate.2.2.1
  have rat:Tendsto (fun t:ℂ=>K*(depth t/lineScale a t)) (𝓝[≠] 0) (𝓝 0):=by
    simpa only [depth,lineScale,inv_pow,mul_zero] using (tendsto_const_nhds (x:=K)).mul rate.1
  refine ⟨td,sc,?_⟩;filter_upwards [rat.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) zero_lt_one)] with t bound nz small
  change t≠0 at nz
  have sp:0<lineScale a t:=inv_pos.mpr (pow_pos (norm_pos_iff.mpr nz) _)
  refine ⟨nz,(show ‖t‖<1 by simpa using small).le,?_⟩
  rw [←mul_div_assoc,div_lt_one sp] at bound;exact bound.le
end EAC.ResultI.Weighted15.Leaf16.First
end

