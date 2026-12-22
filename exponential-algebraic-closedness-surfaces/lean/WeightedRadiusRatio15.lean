module
public import WeightedFlatPencil15
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

def radialMass (e:Fin n→ℕ) (z:Vec n):ℝ:=∑i,‖z i^e i‖^2
def radialRatio (e:Fin n→ℕ) (p:ℂ) (z:Vec n):ℝ:=‖homogeneousPencil e p z‖^2/radialMass e z

theorem radial_mass_pos (e:Fin n→ℕ) {z:Vec n} (ne:z≠0) : 0<radialMass e z := by
  obtain ⟨i,hi⟩:∃i,z i≠0:=by by_contra! no;exact ne (funext no)
  exact Finset.sum_pos' (fun i _=>sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_pos (norm_pos_iff.mpr (pow_ne_zero _ hi))⟩

theorem radial_mass_scale (w e:Fin n→ℕ) (L:ℕ) (deg:∀i,w i*e i=L) (t:ℂ) (z:Vec n):
    radialMass e (weightScale w t z)=‖t^L‖^2*radialMass e z := by
  simp only [radialMass,weightScale,mul_pow,← pow_mul,deg,norm_mul,Finset.mul_sum]

theorem radial_ratio_scale (w e:Fin n→ℕ) (L:ℕ) (deg:∀i,w i*e i=L) (p t:ℂ) (nz:t≠0)
    (z:Vec n):radialRatio e p (weightScale w t z)=radialRatio e p z := by
  rw [radialRatio,radialRatio,homogeneous_pencil_scale w e L deg,radial_mass_scale w e L deg,norm_mul,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (pow_ne_zero L nz)))

theorem pencil_analytic (e:Fin n→ℕ) (p:ℂ) (z:Vec n):AnalyticAt ℂ (homogeneousPencil e p) z := by
  unfold homogeneousPencil StrictInitial.weight homogeneousCoordinates
  apply Finset.analyticAt_fun_sum;intro i _
  exact analyticAt_const.mul (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt z).pow _)

theorem radial_mass_smooth (e:Fin n→ℕ) : ContDiff ℝ ∞ (radialMass e) := by
  unfold radialMass
  apply ContDiff.sum;intro i _
  apply ContDiff.norm_sq (𝕜:=ℝ)
  fun_prop

theorem radial_ratio_smooth (e:Fin n→ℕ) (p:ℂ) {z:Vec n} (nz:z≠0) :
    ContDiffAt ℝ ∞ (radialRatio e p) z := by
  have hp:ContDiffAt ℝ ∞ (homogeneousPencil e p) z:=by
    unfold homogeneousPencil StrictInitial.weight homogeneousCoordinates
    apply ContDiffAt.sum;intro i _
    apply ContDiffAt.mul contDiffAt_const
    fun_prop
  exact (hp.norm_sq (𝕜:=ℝ)).div (radial_mass_smooth e).contDiffAt (radial_mass_pos e nz).ne'

def flatBlend (ε r:ℝ):ℝ:=
  (1-Real.smoothTransition ((r-ε)/ε))+Real.smoothTransition ((r-ε)/ε)*r

theorem flatBlend_pos {ε:ℝ} (ep:0<ε) {r:ℝ} (nn:0≤r) : 0<flatBlend ε r := by
  let q:=Real.smoothTransition ((r-ε)/ε)
  have hq:0≤q:=Real.smoothTransition.nonneg _
  have le:q≤1:=Real.smoothTransition.le_one _
  by_cases eq:q=1
  · have rr:0<r:=by
      by_contra! h
      have z:q=0:=Real.smoothTransition.zero_iff_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) ep.le)
      linarith
    change 0<(1-q)+q*r;rw [eq];linarith
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne le eq)) (mul_nonneg hq nn)

theorem flatBlend_high {ε r:ℝ} (ep:0<ε) (high:2*ε≤r) : flatBlend ε r=r := by
  rw [flatBlend,Real.smoothTransition.one_of_one_le ((le_div_iff₀ ep).mpr (by linarith))]
  ring
end EAC.ResultI.Weighted15
end
