module
public import WeightedLogCover16
public import Mathlib.Analysis.Complex.RemovableSingularity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
def rootDisc (h:ℝ)(m:ℕ):Set ℂ:=ball 0 (Real.exp (h/m))
theorem log_mem_half {h:ℝ}{m:ℕ}(mp:0<m){z:ℂ}(hz:z∈rootDisc h m)(zn:z≠0):
    (m:ℂ)*Complex.log z ∈ half h:=by
  have pos:0<(m:ℝ):=by exact_mod_cast mp
  have small:Real.log ‖z‖<h/(m:ℝ):=by
    rw [←Real.exp_lt_exp,Real.exp_log (norm_pos_iff.mpr zn)];simpa [rootDisc,dist_zero_right] using hz
  change ((m:ℂ)*Complex.log z).re<h
  simp only [mul_re,natCast_re,natCast_im,zero_mul,sub_zero,log_re]
  simpa [mul_comm] using (lt_div_iff₀ pos).mp small
/-- Genuine ramified-disc descent. Periodicity is only by this branch's specified
period m; the logarithm used in the definition may cross its principal cut. -/
theorem fill_period {g:ℂ→ℂ}{h:ℝ}{m:ℕ}(mp:0<m)(per:Periodic g ((m:ℂ)*turn))
    (an:AnalyticOnNhd ℂ g (half h)){C:ℝ}(bound:∀z∈half h,‖g z‖≤C):
    ∃f:ℂ→ℂ,AnalyticOnNhd ℂ f (rootDisc h m) ∧
      ∀z∈rootDisc h m,z≠0→∀L:ℂ,Complex.exp L=z→f z=g ((m:ℂ)*L):=by
  let f:=fun z:ℂ=>g ((m:ℂ)*Complex.log z)
  have pull(z:ℂ)(L:ℂ)(en:Complex.exp L=z):f z=g ((m:ℂ)*L):=by
    have zz:z≠0:=en ▸ Complex.exp_ne_zero L
    obtain ⟨n,hn⟩:=Complex.exp_eq_exp_iff_exists_int.mp ((Complex.exp_log zz).trans en.symm)
    dsimp [f];change Complex.log z=L+(n:ℂ)*turn at hn
    rw [hn,show (m:ℂ)*(L+(n:ℂ)*turn)=(m:ℂ)*L+(n:ℂ)*((m:ℂ)*turn) by ring,per.int_mul n]
  have af(z)(hz:z∈rootDisc h m)(zz:z≠0):AnalyticAt ℂ f z:=by
    let L:=fun w:ℂ=>Complex.log z+Complex.log (w/z)
    have atz:L z=Complex.log z:=by simp [L,div_self zz]
    have a:AnalyticAt ℂ L z:=by
      apply analyticAt_const.add
      exact (analyticAt_id.div analyticAt_const zz).clog (by simp [div_self zz,one_mem_slitPlane])
    have hol:=an ((m:ℂ)*L z) (atz ▸ log_mem_half mp hz zz)
    have ma:AnalyticAt ℂ (fun w=>(m:ℂ)*L w) z:=analyticAt_const.mul a
    apply (hol.comp (f:=fun w=>(m:ℂ)*L w) ma).congr
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z∈({0}:Set ℂ)ᶜ from zz)] with w hw
    have en:Complex.exp (L w)=w:=by rw [show L w=Complex.log z+Complex.log (w/z) from rfl,Complex.exp_add,Complex.exp_log zz,Complex.exp_log (div_ne_zero hw zz)];field_simp
    exact (pull _ _ en).symm
  let V:=rootDisc h m
  have vn:V∈𝓝 0:=isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos _))
  have hd:DifferentiableOn ℂ f (V \ {0}):=fun z hz=>(af z hz.1 hz.2).differentiableAt.differentiableWithinAt
  have hb:BddAbove (norm ∘ f '' (V \ {0})):=⟨C,by rintro _ ⟨z,hz,rfl⟩;exact bound _ (log_mem_half mp hz.1 hz.2)⟩
  let k:=update f 0 (limUnder (𝓝[≠] 0) f)
  have hk:DifferentiableOn ℂ k V:=Complex.differentiableOn_update_limUnder_of_bddAbove vn hd hb
  refine ⟨k,hk.analyticOnNhd isOpen_ball,?_⟩
  intro z hz zz L en
  change update f 0 _ z=_;rw [update_of_ne zz];exact pull _ _ en
end EAC.ResultI.Weighted15.Divisor16
end
