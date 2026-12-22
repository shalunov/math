module
public import WeightedRadiusRatio15
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace
open scoped ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

def flatRadius (e:Fin n→ℕ) (p:ℂ) (ε:ℝ) (a L:ℕ) (z:Vec n):ℝ:=
  (a:ℝ)/(2*L)*Real.log (radialMass e z * flatBlend ε (radialRatio e p z))

theorem flat_radius_smooth (e:Fin n→ℕ) (p:ℂ) {ε:ℝ} (ep:0<ε) (a L:ℕ)
    {z:Vec n} (nz:z≠0):ContDiffAt ℝ ∞ (flatRadius e p ε a L) z:=by
  have non:0≤radialRatio e p z:=div_nonneg (sq_nonneg _) (radial_mass_pos _ nz).le
  have h:ContDiffAt ℝ ∞ (fun z=>flatBlend ε (radialRatio e p z)) z:=by
    have r:=radial_ratio_smooth e p nz
    have s:ContDiffAt ℝ ∞ (fun z=>Real.smoothTransition ((radialRatio e p z-ε)/ε)) z:=
      Real.smoothTransition.contDiffAt.comp z ((r.sub contDiffAt_const).div_const ε)
    exact (contDiffAt_const.sub s).add (s.mul r)
  exact contDiffAt_const.mul (((radial_mass_smooth e).contDiffAt.mul h).log
    (mul_pos (radial_mass_pos _ nz) (flatBlend_pos ep non)).ne')

theorem flat_radius_scale (w e:Fin n→ℕ) (L:ℕ) (lp:0<L) (deg:∀i,w i*e i=L)
    (p t:ℂ) (tn:t≠0) {ε:ℝ} (ep:0<ε) (a:ℕ) {z:Vec n} (nz:z≠0):
    flatRadius e p ε a L (weightScale w t z)=(a:ℝ)*Real.log ‖t‖+flatRadius e p ε a L z:=by
  have non:0≤radialRatio e p z:=div_nonneg (sq_nonneg _) (radial_mass_pos _ nz).le
  rw [flatRadius,flatRadius,radial_mass_scale w e L deg,radial_ratio_scale w e L deg p t tn,mul_assoc,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (pow_ne_zero _ tn))) (mul_pos (radial_mass_pos _ nz) (flatBlend_pos ep non)).ne',
    Real.log_pow,norm_pow,Real.log_pow]
  have l:(L:ℝ)≠0:=by exact_mod_cast lp.ne'
  field_simp;ring

theorem flat_radius_local (e:Fin n→ℕ) (p:ℂ) {ε:ℝ} (ep:0<ε) (a L:ℕ)
    {z:Vec n} (nz:z≠0) (hi:2*ε<radialRatio e p z):
    flatRadius e p ε a L =ᶠ[𝓝 z] (fun x=>(a:ℝ)/L*Real.log ‖homogeneousPencil e p x‖) := by
  have g:∀ᶠ x in 𝓝 z,2*ε<radialRatio e p x:=(radial_ratio_smooth e p nz).continuousAt.eventually
    (lt_mem_nhds hi)
  filter_upwards [g,eventually_ne_nhds nz] with x hx xn
  rw [flatRadius,flatBlend_high ep hx.le,radialRatio,mul_div_cancel₀ _ (radial_mass_pos _ xn).ne',Real.log_pow]
  ring

/-- Pluriharmonic in the curve-test sense on a neighbourhood of the chosen
rays: the pullback along EVERY holomorphic disk is harmonic. -/
theorem flat_radius_harmonic (e:Fin n→ℕ) (p:ℂ) {ε:ℝ} (ep:0<ε) (a L:ℕ)
    (γ:ℂ→Vec n) (u:ℂ) (ana:AnalyticAt ℂ γ u) (nz:γ u≠0)
    (hi:2*ε<radialRatio e p (γ u)) : HarmonicAt (flatRadius e p ε a L ∘ γ) u := by
  have pn:homogeneousPencil e p (γ u)≠0:=by intro h;simp [radialRatio,h] at hi;linarith
  let f:=homogeneousPencil e p ∘ γ
  have eq:(flatRadius e p ε a L ∘ γ) =ᶠ[𝓝 u] ((a:ℝ)/L) • (fun v=>Real.log ‖f v‖):=
    (flat_radius_local e p ep a L nz hi).comp_tendsto ana.continuousAt.tendsto
  apply (harmonicAt_congr_nhds eq).mpr
  have af:AnalyticAt ℂ f u:=(pencil_analytic e p _).comp ana
  exact (af.harmonicAt_log_norm pn).const_smul
end EAC.ResultI.Weighted15
end
