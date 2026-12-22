module
public import StrictUndisplacedMollifier16
public import OrdinaryClosedPieces16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16.Density
variable {n d:ℕ}
abbrev Rate (n:ℕ):=WeightCone n

def raw (B:Rate n→L[ℝ]Rate d)(Q:Rate n→L[ℝ]ℝ×ℝ)(U:Set (Rate d))(τ:(ℝ×ℝ)→ℝ)(m ε:ℝ)(x:Rate n):ℝ:=
  if B x∈U then (m/ε^2)*τ (ε⁻¹ • Q x) else 0

def coeff (B:Rate n→L[ℝ]Rate d)(Q:Rate n→L[ℝ]ℝ×ℝ)(U:Set (Rate d))(τ:(ℝ×ℝ)→ℝ)(κ:Rate n→ℝ)(m ε:ℝ)(z:Rate n):ℝ:=
  ∫u,κ u*raw B Q U τ m ε (z-ε • u)

theorem integral_formula (B:Rate n→L[ℝ]Rate d)(Q:Rate n→L[ℝ]ℝ×ℝ)(U:Set (Rate d))(τ:(ℝ×ℝ)→ℝ)(κ:Rate n→ℝ)(m ε:ℝ)(ep:0<ε)(z:Rate n):
    coeff B Q U τ κ m ε z=∫v,((ε^n)⁻¹*κ (ε⁻¹ • v))*raw B Q U τ m ε (z-v):=by
  let F:=fun v:Rate n=>κ (ε⁻¹ • v)*raw B Q U τ m ε (z-v)
  have scale:=Measure.integral_comp_smul_of_nonneg volume F ε (hR:=ep.le)
  simp only [F,smul_smul,inv_mul_cancel₀ ep.ne',one_smul,Module.finrank_pi,Fintype.card_fin,smul_eq_mul] at scale
  unfold coeff;rw [scale,←integral_const_mul]
  apply integral_congr_ae;filter_upwards with v;ring

theorem raw_meas (B:Rate n→L[ℝ]Rate d)(Q:Rate n→L[ℝ]ℝ×ℝ){U:Set (Rate d)}(um:MeasurableSet U){τ:(ℝ×ℝ)→ℝ}(tm:Measurable τ)(m ε:ℝ):Measurable (raw B Q U τ m ε):=by
  have cm: Continuous (fun x:Rate n=>ε⁻¹ • Q x):=Q.continuous.const_smul (ε⁻¹)
  exact Measurable.ite (B.continuous.measurable um) (measurable_const.mul (tm.comp cm.measurable)) measurable_const

theorem raw_bounds (B:Rate n→L[ℝ]Rate d)(Q:Rate n→L[ℝ]ℝ×ℝ)(U:Set (Rate d)){τ:(ℝ×ℝ)→ℝ}{m b ε:ℝ}(mn:0≤m)(bn:0≤b)(th:∀y,0≤τ y ∧ τ y≤b)(x:Rate n):
    0≤raw B Q U τ m ε x ∧ raw B Q U τ m ε x≤(m/ε^2)*b:=by
  unfold raw;split
  · exact ⟨mul_nonneg (by positivity) (th _).1,mul_le_mul_of_nonneg_left (th _).2 (by positivity)⟩
  · exact ⟨le_rfl,by positivity⟩

theorem coeff_integrable (B:Rate n→L[ℝ]Rate d)(Q:Rate n→L[ℝ]ℝ×ℝ){U:Set (Rate d)}(um:MeasurableSet U){τ:(ℝ×ℝ)→ℝ}(tm:Measurable τ){κ:Rate n→ℝ}(ki:Integrable κ){m b ε:ℝ}(mn:0≤m)(bn:0≤b)(th:∀y,0≤τ y ∧ τ y≤b)(z:Rate n):
    Integrable (fun u=>κ u*raw B Q U τ m ε (z-ε • u)):=by
  have cm:Continuous (fun u:Rate n=>z-ε • u):=continuous_const.sub (continuous_id.const_smul ε)
  apply ki.mul_bdd (c:=(m/ε^2)*b) (g:=fun u=>raw B Q U τ m ε (z-ε • u))
  · exact ((raw_meas B Q um tm m ε).comp cm.measurable).aestronglyMeasurable
  · filter_upwards with u;rw [Real.norm_eq_abs,abs_of_nonneg (raw_bounds B Q U mn bn th _).1];exact (raw_bounds B Q U mn bn th _).2

theorem bounds (B:Rate n→L[ℝ]Rate d)(Q:Rate n→L[ℝ]ℝ×ℝ){U:Set (Rate d)}(um:MeasurableSet U){τ:(ℝ×ℝ)→ℝ}(tm:Measurable τ){κ:Rate n→ℝ}(ki:Integrable κ)(kn:∀u,0≤κ u)(unit:∫u,κ u=1){m b ε:ℝ}(mn:0≤m)(bn:0≤b)(th:∀y,0≤τ y ∧ τ y≤b)(z:Rate n):
    0≤coeff B Q U τ κ m ε z ∧ coeff B Q U τ κ m ε z≤(m/ε^2)*b:=by
  refine ⟨integral_nonneg (fun u=>mul_nonneg (kn _) (raw_bounds B Q U mn bn th _).1),?_⟩
  calc _ ≤ ∫u,κ u*((m/ε^2)*b):=integral_mono (coeff_integrable B Q um tm ki mn bn th z) (ki.mul_const _) (fun u=>mul_le_mul_of_nonneg_left (raw_bounds B Q U mn bn th _).2 (kn _))
       _ = _:=by rw [integral_mul_const,unit,one_mul]
end EAC.ResultI.StrictCone.Newton16.Density
end
