module
public import WeightedFluxIntegrable15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace EAC.ResultI.Weighted15

/-- The signed shell densities in the logarithmic angular coordinate y=log h.
The hypotheses are precisely the two test identities and the geometric PSD / no-curvature
conditions; no limit estimate or vanishing of longitudinal energy is assumed. -/
theorem shell_energy_zero {μ:Measure ℝ} {β e:ℝ} (bp:0<β)
    (E C F U:ℝ→ℝ) (ie:Integrable E μ) (ic:Integrable C μ)
    (iff:Integrable F μ) (iu:Integrable U μ) (supp:∀ᵐ y ∂μ,y≤0)
    (psd:∀ᵐ y ∂μ,0≤E y ∧ 0≤F y ∧ C y^2≤E y*F y)
    (gap:∀ᵐ y ∂μ,y<e→U y≤0)
    (id₁:∀w,ShellTest w→(∫ y,w y*U y ∂μ)=∫ y,firstFlux β w E C y ∂μ)
    (id₂:∀v,ShellTest v→(∫ y,secondFlux β v C F y ∂μ)=0) : F=ᵐ[μ]0 := by
  let B:ℝ:=2*(β+2)
  have bpos:0<B:=by dsimp [B];positivity
  let H:ℝ:=Real.exp (-β*e)*(∫ y,max (U y) 0 ∂μ)
  have ef:∀ᵐ y ∂μ,0≤F y:=psd.mono fun _ p=>p.2.1
  have bounded (m j:ℕ) (mj:m≤j): ((j:ℝ)/B)*(∫ y in Ici (-(m:ℝ)),F y ∂μ)≤H:=by
    obtain ⟨r⟩:=radial_ramp bp j
    let w:=radialWeight r
    let v:ℝ→ℝ:=fun y=>r.a y*w y
    let Q:ℝ→ℝ:=fun y=>firstFlux β w E C y+secondFlux β v C F y
    obtain ⟨tw,tv,wd,vd,wn⟩:=radial_weight_tests bp r
    have iq₁:Integrable (firstFlux β w E C) μ:=(shell_flux_integrable supp β tw ie ic iff).1
    have iq₂:Integrable (secondFlux β v C F) μ:=(shell_flux_integrable supp β tv ie ic iff).2
    have iq:Integrable Q μ:=iq₁.add iq₂
    have equ:(∫ y,Q y ∂μ)=∫ y,w y*U y ∂μ:=by
      dsimp [Q];rw [integral_add iq₁ iq₂,id₂ _ tv,add_zero,id₁ _ tw]
    have iuw:Integrable (fun y=>w y*U y) μ:=(shell_test_products supp tw iu).1
    have upper:(∫ y,Q y ∂μ)≤H:=by
      rw [equ];change _ ≤ Real.exp (-β*e)*(∫ y,max (U y) 0 ∂μ)
      rw [←integral_const_mul]
      apply integral_mono_ae iuw (iu.pos_part.const_mul _)
      filter_upwards [gap,supp] with y gy sy
      have wp:0≤w y:=(Real.exp_pos _).le
      rcases lt_or_ge y e with lt|ge
      · exact (mul_nonpos_of_nonneg_of_nonpos wp (gy lt)).trans (mul_nonneg (Real.exp_pos _).le (le_max_right ..))
      · exact (mul_le_mul_of_nonneg_left (le_max_left ..) wp).trans
          (mul_le_mul_of_nonneg_right ((wn y sy).2.trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg bp.le (sub_nonneg.mpr ge)]))) (le_max_right ..))
    let T:=Ici (-(m:ℝ))
    have im:MeasurableSet T:=measurableSet_Ici
    have ir:Integrable (T.indicator F) μ:=iff.indicator im
    have lower:∀ᵐ y ∂μ, (j:ℝ)/B*(T.indicator F y) ≤ Q y:=by
      filter_upwards [psd,supp] with y p sy
      let a:=r.a y;let d:=deriv r.a y;let k:=shellKappa β a
      have kb:k*(1+a)=β*a-2:=div_mul_cancel₀ _ (by linarith [r.floor y,(by positivity:0≤2/β)])
      have dy:=shell_psd_lower bp (r.floor y) (r.slope y).1 (r.slope y).2 p.1 p.2.1 p.2.2
      have form:Q y=w y*((β-k)*E y+(2*(1+k)+d)*C y+(a*(1+k)-d)*F y):=by
        change ((β*w y+deriv w y)*E y-deriv w y*C y)+
          ((β*(a*w y)+deriv v y)*C y+(a*w y-deriv v y)*F y)=_
        rw [(wd y).deriv,(vd y).deriv]
        change ((β*w y+-k*w y)*E y- -k*w y*C y)+
          ((β*(a*w y)+(d-a*k)*w y)*C y+(a*w y-(d-a*k)*w y)*F y)=_
        linear_combination -(w y*C y)*kb
      rw [form]
      have wp:1≤w y:=(wn y sy).1
      have hn:0≤(1+a)/B*F y:=mul_nonneg (div_nonneg (by linarith [r.floor y,(by positivity:0≤2/β)]) bpos.le) p.2.1
      have wt: (1+a)/B*F y ≤ w y*((β-k)*E y+(2*(1+k)+d)*C y+(a*(1+k)-d)*F y):=
        (le_mul_of_one_le_left hn wp).trans (mul_le_mul_of_nonneg_left dy (zero_le_one.trans wp))
      apply le_trans _ wt
      by_cases mem:y∈T
      · rw [Set.indicator_of_mem mem]
        apply mul_le_mul_of_nonneg_right _ p.2.1
        apply div_le_div_of_nonneg_right _ bpos.le
        have ym:-(m:ℝ)≤y:=mem
        have jm:(m:ℝ)≤j:=by exact_mod_cast mj
        dsimp [a];rw [r.plateau y (by linarith)];linarith [(by positivity:0≤2/β)]
      · rw [Set.indicator_of_notMem mem,mul_zero];exact hn
    have both:=(integral_mono_ae (ir.const_mul ((j:ℝ)/B)) iq lower).trans upper
    rwa [integral_const_mul,integral_indicator im] at both
  have trunc (m:ℕ):F=ᵐ[μ.restrict (Ici (-(m:ℝ)))]0:=by
    have p:=integral_nonneg_of_ae (ae_restrict_of_ae ef (s:=Ici (-(m:ℝ))))
    apply (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae ef) iff.integrableOn).mp
    apply le_antisymm _ p
    by_contra! pos
    let X:ℝ:=∫ y in Ici (-(m:ℝ)),F y ∂μ
    obtain ⟨j,hj⟩:=exists_nat_gt (H*B/X)
    have jb:=bounded m (max j m) (le_max_right ..)
    have up: H*B<(j:ℝ)*X:=(div_lt_iff₀ pos).mp hj
    have jm:(j:ℝ)≤(max j m:ℕ):=by exact_mod_cast le_max_left j m
    have le : (max j m:ℝ)*X ≤ H*B:=by
      have eq:((max j m:ℕ):ℝ)/B*X=(((max j m:ℕ):ℝ)*X)/B:=by ring
      change ((max j m:ℕ):ℝ)/B*X≤H at jb;rw [eq] at jb
      simpa only [Nat.cast_max] using (div_le_iff₀ bpos).mp jb
    have ext: (j:ℝ)*X ≤ (max j m:ℝ)*X:=mul_le_mul_of_nonneg_right (le_max_left ..) pos.le
    linarith
  have all:∀m:ℕ,∀ᵐ y ∂μ,y∈Ici (-(m:ℝ))→F y=0:=fun m=>
    (ae_restrict_iff' measurableSet_Ici).mp (trunc m)
  filter_upwards [ae_all_iff.mpr all] with y hy
  obtain ⟨m,hm⟩:=exists_nat_gt (-y)
  exact hy m (show -(m:ℝ)≤y by linarith)
end EAC.ResultI.Weighted15
end
