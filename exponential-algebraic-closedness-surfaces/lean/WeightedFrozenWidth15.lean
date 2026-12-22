module
public import WeightedCurrentDilation15
public import WeightedSurfaceBound15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Nonzero wall product survives at a strictly positive fixed first smoothing
width, uniformly as the second width tends to zero. -/
theorem frozen_width {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    {π:Vec n→Vec ((r+1)+1)} (cl:CycleClosed S π) (p q:Fin r→Normal14.BP n)
    {f:Vec n→ℂ} (fs:Smooth f) (fc:HasCompactSupport f) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ)
    (hn:wallCurrent S π p q f A B≠0):
    ∃ε:ℝ,0<ε ∧ ∃c:ℝ,0<c ∧ ∀ᶠm in atTop,c≤‖leviAction S π p q f (wall A ε) (wall B (width m))‖:=by
  obtain ⟨L,⟨C,cn,bd⟩,_⟩:=wall_exact_limit S pr up π cl p q f fs fc A B
  have lim:Tendsto (fun m=>leviAction S π p q f (wall A (width m)) (wall B (width m))) atTop (𝓝 L):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds
      (by simpa using (width_lim.add width_lim).mul_const C)
      (fun _=>norm_nonneg _) (fun m=>bd _ _ (width_pos m) (width_pos m))
  have hp:0<‖L‖:=norm_pos_iff.mpr (lim.limUnder_eq ▸ hn)
  let ε:=‖L‖/(4*(C+1))
  have ep:0<ε:=div_pos hp (by positivity)
  have hq:ε*(4*(C+1))=‖L‖:=div_mul_cancel₀ _ (by positivity)
  refine ⟨ε,ep,‖L‖/2,by positivity,?_⟩
  filter_upwards [width_lim.eventually (gt_mem_nhds ep)] with m hm
  have e:=(bd ε (width m) ep (width_pos m)).trans (mul_le_mul_of_nonneg_right (add_le_add_right hm.le ε) cn)
  have t:=norm_sub_norm_le L (leviAction S π p q f (wall A ε) (wall B (width m)))
  rw [norm_sub_rev] at t
  nlinarith

/-- Local smooth-graph approximation and its frozen-width vague limit both
detect the mass from the original nonzero wall test, even for singular S. -/
theorem frozen_measure {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    {π:Vec n→Vec 2} (cl:CycleClosed S π) (bank:TraceBank S π)
    {f:Vec n→ℂ} (fs:Smooth f) (fk:HasCompactSupport f)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (hn:wallCurrent S π emptyRows emptyRows f A B≠0)
    (U:Ultrafilter ℕ) (late:(U:Filter ℕ)≤atTop):
    ∃ε:ℝ,0<ε ∧ ∃ν:Measure (Vec n),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (∀g:C_c(Vec n,ℝ),Tendsto (fun t=>∫x,g x ∂bank.graphMeasure (chartMixed A B ε (width t))) U (𝓝 (∫x,g x ∂ν))) ∧
      0 < ∫x,‖f x‖ ∂ν:=by
  obtain ⟨ε,ep,c,cp,lb⟩:=frozen_width pr up cl emptyRows emptyRows fs fk A B hn
  obtain ⟨ν,reg,fin,lim⟩:=mixed_vague_cluster pr up π bank A B U (fun _=>ε) width (fun _=>ep) width_pos
  refine ⟨ε,ep,ν,reg,fin,lim,?_⟩
  let g:C_c(Vec n,ℝ):=⟨⟨fun x=>‖f x‖,fs.continuous.norm⟩,fk.comp_left (norm_zero (E:=ℂ))⟩
  apply (mul_pos (by norm_num : (0:ℝ)<16) cp).trans_le
  apply ge_of_tendsto (lim g)
  filter_upwards [lb.filter_mono late] with m hm
  let μ:=bank.graphMeasure (chartMixed A B ε (width m))
  letI :IsFiniteMeasureOnCompacts μ:=⟨fun {K} kc=>by
    obtain ⟨M,mf,b⟩:=mixed_mass_finite S pr up A B K kc
    rw [show μ K=_ from bank.graphMeasure_apply _ K kc.isClosed.measurableSet]
    exact (b π bank _ _ ep (width_pos m)).trans_lt mf.lt_top⟩
  have int:Integrable f μ:=fs.continuous.integrable_of_hasCompactSupport fk
  have h:=surface_absolute_bound pr up bank f fs.continuous fk A B ep (width_pos m)
  change _≤∫⁻x,‖f x‖ₑ ∂μ at h
  rw [←ofReal_integral_norm_eq_lintegral_enorm int,←ofReal_norm] at h
  have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x=>norm_nonneg (f x))),ENNReal.toReal_ofReal (norm_nonneg _),norm_mul] at hr
  norm_num at hr
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤16)).trans hr
end EAC.ResultI.Weighted15.Fan
end
