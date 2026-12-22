module
public import StrictQuasiordinary16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ}

def clamp (z:Vec d):Vec d:=((max ‖z‖ 1)⁻¹:ℝ) • z
theorem clamp_cont:Continuous (clamp (d:=d)):=by
  exact ((continuous_norm.max continuous_const).inv₀ (fun x=>ne_of_gt ((zero_lt_one.trans_le (le_max_right _ _)):0<max ‖x‖ 1))).smul continuous_id
theorem clamp_id {z:Vec d} (hz:z∈ball 0 1):clamp z=z:=by
  simp [clamp,max_eq_right (mem_ball_zero_iff.mp hz).le]
theorem clamp_le (z:Vec d):‖clamp z‖≤1:=by
  have pos:0<max ‖z‖ 1:=zero_lt_one.trans_le (le_max_right _ _)
  rw [clamp,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos pos,inv_mul_le_iff₀ pos,mul_one]
  exact le_max_left _ _

/-- Analytic germs may be used as the base of the proper finite-cover
construction: radial truncation is continuous outside the box and literally
unchanged across the interior where complex analyticity is used. -/
theorem normalize_germ (b:Vec d→Vec d) (ab:AnalyticAt ℂ b 0) (p:Vec d→Prop) (hp:∀ᶠ z in 𝓝 (0:Vec d),p z):
    ∃s:ℝ,0<s ∧ ∃B:Vec d→Vec d,Continuous B ∧ AnalyticOnNhd ℂ B (ball 0 1) ∧
      ∀z∈ball (0:Vec d) 1,B z=b ((s:ℂ) • z) ∧ p ((s:ℂ) • z):=by
  obtain ⟨r,rp,h⟩:=Metric.mem_nhds_iff.mp (ab.eventually_analyticAt.and hp)
  let s:=r/2
  have sp:0<s:=by dsimp [s];positivity
  let lift (z:Vec d):=(s:ℂ) • clamp z
  have al (z):lift z∈ball 0 r:=by
    rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
    have :=mul_le_mul_of_nonneg_left (clamp_le z) sp.le;dsimp [s] at *;linarith
  let B (z:Vec d):=b (lift z)
  have li:Continuous lift:=(continuous_const (y:=(s:ℂ))).smul clamp_cont
  have globe (z):ContinuousAt B z:=(h (al z)).1.continuousAt.comp li.continuousAt
  have eq (z) (hz:z∈ball (0:Vec d) 1):lift z=(s:ℂ) • z:=congrArg ((s:ℂ) • ·) (clamp_id hz)
  refine ⟨s,sp,B,continuous_iff_continuousAt.mpr globe,?_,?_⟩
  · intro z hz;apply (h (al z)).1.comp
    apply (scale_an (s:ℂ) z).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact (eq x hx).symm
  intro z hz;exact ⟨congrArg b (eq z hz),eq z hz ▸ (h (al z)).2⟩

theorem mon_scale_power {f:Vec d→ℂ} (hf:IsMonomial f) (s:ℝ) (sp:0<s) (m:ℕ) (mp:0<m):
    IsMonomial (fun t=>f ((s:ℂ) • powers m t)):=by
  obtain ⟨a,u,au,nu,e⟩:=hf
  let c:=monom a (fun _=>(s:ℂ))
  have nc:c≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (Complex.ofReal_ne_zero.mpr sp.ne'))
  have pp:powers m (0:Vec d)=0:=funext (fun _=>zero_pow mp.ne')
  have az:AnalyticAt ℂ (fun t:Vec d=>(s:ℂ) • powers m t) 0:=(scale_an _ _).comp (powers_an _ _)
  have az0:(s:ℂ) • powers m (0:Vec d)=0:=by rw [pp,smul_zero]
  have au':AnalyticAt ℂ u ((s:ℂ) • powers m 0):=az0.symm ▸ au
  have comp:AnalyticAt ℂ (fun t=>u ((s:ℂ) • powers m t)) 0:=AnalyticAt.comp (f:=fun t:Vec d=>(s:ℂ) • powers m t) au' az
  refine ⟨fun j=>m*a j,fun t=>c*u ((s:ℂ) • powers m t),analyticAt_const.mul comp,by simpa only [az0] using mul_ne_zero nc nu,?_⟩
  have trend:Tendsto (fun t:Vec d=>(s:ℂ) • powers m t) (𝓝 0) (𝓝 0):=by convert az.continuousAt.tendsto using 2;exact az0.symm
  filter_upwards [trend.eventually e] with t h
  rw [h,scalar_prefix,powers_monom];unfold c;ring

end EAC.ResultI.Toric16.Kummer
end
