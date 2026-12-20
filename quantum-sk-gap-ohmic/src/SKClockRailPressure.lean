module
public import SKClockRailTail
public import SKProjectedGramCrop
public import SKProjectedPressureGate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Set Finset ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {n : ℕ} {I : Type} [Fintype I]

private theorem rail_retained_residual {e : I→ClockVector} (he : Orthonormal ℝ e)
    (x y : Rail 1) :
    |inner ℝ (spinVector x) (spinVector y) -
      ∑ u,railFeature e x u*railFeature e y u|≤‖tailRail e x‖*‖tailRail e y‖ := by
  rw [rail_gram_split he,add_sub_cancel_left]
  exact abs_real_inner_le_norm _ _

theorem actual_rail_covariance_budget (hn : 0<n) (β : ℝ)
    {e : I→ClockVector} (he : Orthonormal ℝ e) {x y : Fin n→Rail 1} {ρ : ℝ}
    (hx : siteAverage (fun p=>‖tailRail e p‖^2) x≤ρ)
    (hy : siteAverage (fun p=>‖tailRail e p‖^2) y≤ρ) :
    rowDot (fun j z=>rails β (joinRails z) j) x y ≤
      rowDot (projectedBond β (railFeature e)) x y + (n:ℝ)*β^2*ρ := by
  let A (z : Fin n→Rail 1) (j : Bond n) := inner ℝ (spinVector (z j.1)) (spinVector (z j.2))
  let B (z : Fin n→Rail 1) (j : Bond n) := ∑ u,railFeature e (z j.1) u*railFeature e (z j.2) u
  have ha (j : Bond n) : |A y j|≤1 := by
    simpa [A,spinVector_unit] using (abs_real_inner_le_norm (spinVector (y j.1)) (spinVector (y j.2)))
  have hb (j : Bond n) : |B x j|≤1 := railRetained_gram_bound he _ _
  have hg := residual_gram_budget (A x) (B x) (A y) (B y)
    (fun i=>‖tailRail e (x i)‖) (fun i=>‖tailRail e (y i)‖) ha hb
    (fun j=>rail_retained_residual he _ _) (fun j=>rail_retained_residual he _ _)
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hxt : (∑ i,‖tailRail e (x i)‖^2)≤(n:ℝ)*ρ := by
    unfold siteAverage at hx
    rwa [← div_eq_inv_mul,div_le_iff₀ hn',mul_comm] at hx
  have hyt : (∑ i,‖tailRail e (y i)‖^2)≤(n:ℝ)*ρ := by
    unfold siteAverage at hy
    rwa [← div_eq_inv_mul,div_le_iff₀ hn',mul_comm] at hy
  have hgg : (∑ j,A x j*A y j)≤(∑ j,B x j*B y j)+(2*(n:ℝ)^2)*ρ := by
    have hb := mul_le_mul_of_nonneg_left (add_le_add hxt hyt) hn'.le
    nlinarith only [hg,hb]
  have eb (u v : ℝ) : (β/Real.sqrt (2*n)*u)*(β/Real.sqrt (2*n)*v) =
      ((β/Real.sqrt (2*n))^2)*(u*v) := by ring
  unfold rowDot
  simp_rw [original_rail_bond_eq,projectedBond]
  change (∑ j,(β/Real.sqrt (2*n)*A x j)*(β/Real.sqrt (2*n)*A y j))≤
    (∑ j,(β/Real.sqrt (2*n)*B x j)*(β/Real.sqrt (2*n)*B y j))+(n:ℝ)*β^2*ρ
  simp_rw [eb,← Finset.mul_sum]
  rw [div_pow,Real.sq_sqrt (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hgg
    (div_nonneg (sq_nonneg β) (by positivity : 0≤2*(n:ℝ)))
  rw [mul_add] at hmul
  have hh : β^2/(2*(n:ℝ))*(2*(n:ℝ)^2*ρ)=(n:ℝ)*β^2*ρ := by field_simp
  rwa [hh] at hmul

private theorem railFeature_test {e : I→ClockVector} (w : I→ℝ) (x : Rail 1) :
    inner ℝ (∑ u,w u • e u) (spinVector x) = ∑ u,w u*railFeature e x u := by
  simp [sum_inner,real_inner_smul_left,railFeature]

private theorem frame_test_norm {e : I→ClockVector} (he : Orthonormal ℝ e) (w : I→ℝ) :
    ‖∑ u,w u • e u‖^2=∑ u,(w u)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simpa [starRingEnd_apply,pow_two] using (he.inner_sum w w Finset.univ)

/-- For the literal original models, a signed L²-linear sub-Gaussian
one-site bound plus its covariance cap suffices for equality of
corrected limiting pressure and the one-site ring free pressure.
The finite Gram and cutoff conditions of the earlier gate are now
proved, not assumed. -/
theorem corrected_limit_of_rail_MGF {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {F : Kern→ℝ} (hF : CorrectedLimit Γ β F) (K : Kern) {d : ℝ} (hd : 0≤d)
    (hstrict : β^2*d^2<1)
    (hmgf : ∀ f : ClockVector,(∫ x,Real.exp (inner ℝ f (spinVector x)) ∂markedSite Γ β K)
      ≤Real.exp (d/2*‖f‖^2))
    (hvar : ∀ f : ClockVector,(∫ x,(inner ℝ f (spinVector x))^2 ∂markedSite Γ β K)
      ≤d*‖f‖^2) :
    F K = ringFree Γ β K := by
  let ν := markedSite Γ β K
  have : IsProbabilityMeasure ν := markedSite_prob hg hb K
  apply corrected_limit_ring_of_projected_crops hg hb hF K
  intro ε hε
  let ρ := ε/(β^2+1)
  have hρ : 0<ρ := div_pos hε (by positivity)
  let η := (1-β^2*d^2)/(2*(β^2*d+1))
  have hη : 0<η := div_pos (sub_pos.mpr hstrict) (by positivity)
  let D := d+η
  have hD : d<D := lt_add_of_pos_right _ hη
  have ht : (β^2*d+1)*η=(1-β^2*d^2)/2 := by unfold η;field_simp
  have hθ : β^2*d*D<1 := by
    unfold D
    nlinarith only [hstrict,ht,hη]
  obtain ⟨k,e,he,het⟩ := finite_rail_frame ν hρ
  let φ := railFeature e
  have hφ := railFeature_meas e
  have hc := railFeature_bound he
  have hmgf' (w : Fin k→ℝ) :
      (∫ y,Real.exp (∑ v,w v*φ y v) ∂ν) ≤ Real.exp (d/2*(∑ v,(w v)^2)) := by
    simp_rw [φ,← railFeature_test,← frame_test_norm he]
    exact hmgf _
  have hvar' (w : Fin k→ℝ) : (∫ y,(∑ u,φ y u*w u)^2 ∂ν)≤d*(∑ u,w u^2) := by
    simp_rw [φ,mul_comm (railFeature e _ _),← railFeature_test,← frame_test_norm he]
    exact hvar _
  refine ⟨k,φ,hφ,hc,d,D,hd,hθ,hmgf',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),gram_and_tail_crop ν hφ hc hD
    (railTail_sq_tame he) het hvar'] with n hn heS
  obtain ⟨S,hS,hSp,hgood⟩ := heS
  refine ⟨S,hS,hSp,fun x hm=>(hgood x hm).2,?_⟩
  intro x hx y hy
  refine (actual_rail_covariance_budget hn β he (hgood x hx).1 (hgood y hy).1).trans ?_
  apply add_le_add_right
  have hmul : (β^2+1)*ρ=ε := by unfold ρ;field_simp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [hmul,hρ]) (Nat.cast_nonneg _)

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.actual_rail_covariance_budget
#print axioms SK.ProjectedOverlap.corrected_limit_of_rail_MGF
