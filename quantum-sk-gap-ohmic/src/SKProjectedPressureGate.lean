module
public import SKOriginalMarkedSite
public import SKProjectionResidual
public import SKBlockProof

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Set ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {Γ β : ℝ} {K : Kern}

/-- Annealed one-site bound for every actual corrected mark,
obtained with the exact normalized true spin-ring law. -/
theorem corrected_limit_ring_upper (hg : 0≤Γ) (hb : 0<β) {F : Kern→ℝ}
    (hF : CorrectedLimit Γ β F) (K : Kern) : F K ≤ ringFree Γ β K := by
  refine le_of_tendsto (hF K) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have := markedSite_prob hg hb K
  have w := wick_nonpos (μ:=iidPaths (markedSite Γ β K) n) (original_site_field_tame β)
  have e := corrected_total_on_marked_sites hg hb hn K
  have h : (n:ℝ)*correctedPressure n Γ β 1 K ≤ (n:ℝ)*ringFree Γ β K := by
    linarith only [w, show (n:ℝ)*correctedPressure n Γ β 1 K = _ from e]
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn)).mp h

private theorem sqrt_div_linear {a : ℝ} (ha : 0≤a) :
    Tendsto (fun n : ℕ=>Real.sqrt (a*(n:ℝ))/(n:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ=>a/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h
  rw [Real.sqrt_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  change Real.sqrt (a/(n:ℝ)) = Real.sqrt (a*(n:ℝ))/(n:ℝ)
  rw [Real.sqrt_div ha,Real.sqrt_mul ha]
  have he := Real.sq_sqrt hn'.le
  exact (div_eq_div_iff (Real.sqrt_pos.mpr hn').ne' hn'.ne').mpr (by
    rw [mul_assoc,← sq,he])

/-- A sufficient conditional criterion for the exact corrected
physical limit to equal the actual one-site ring free pressure.
At each fixed positive tolerance the rank is fixed before n grows.
The hypothesis exposes the actual positive-mass empirical crop
and covariance residual; no assumed replica collapse is involved. -/
theorem corrected_limit_ring_of_projected_crops (hg : 0≤Γ) (hb : 0<β) {F : Kern→ℝ}
    (hF : CorrectedLimit Γ β F) (K : Kern)
    (h : ∀ ε : ℝ, 0<ε → ∃ k : ℕ, ∃ φ : Rail 1→Fin k→ℝ, Measurable φ ∧
      (∀ p v,|φ p v|≤1) ∧ ∃ d D : ℝ, 0≤d ∧ β^2*d*D<1 ∧
      (∀ w : Fin k→ℝ,(∫ y,Real.exp (∑ v,w v*φ y v) ∂markedSite Γ β K)
        ≤Real.exp (d/2*(∑ v,(w v)^2))) ∧
      ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n→Rail 1), MeasurableSet S ∧
        1/2≤(iidPaths (markedSite Γ β K) n).real S ∧
        (∀ x∈S,∀ w : Fin k→ℝ,(∑ i,(∑ u,φ (x i) u*w u)^2)
          ≤(n:ℝ)*D*(∑ u,(w u)^2)) ∧
        (∀ x∈S,∀ y∈S,
          rowDot (fun e z=>rails β (joinRails z) e) x y ≤
            rowDot (projectedBond β φ) x y + (n:ℝ)*ε)) :
    F K = ringFree Γ β K := by
  refine le_antisymm (corrected_limit_ring_upper hg hb hF K) ?_
  refine le_of_forall_pos_le_add (fun ε hε=>?_ )
  obtain ⟨k,φ,hφ,hc,d,D,hd,hθ,hs,hcrop⟩ := h ε hε
  let B := ∫ g : (Fin k×Fin k)→ℝ,Real.exp ((β^2*d*D)/2*(∑ j,(g j)^2)) ∂white (Fin k×Fin k)
  have hB : 0≤B := integral_nonneg (fun _=>Real.exp_nonneg _)
  let a := 8*B*(β^2*(k:ℝ)^2)
  have ha : 0≤a := by unfold a; positivity
  have := markedSite_prob hg hb K
  have hl : Tendsto (fun n : ℕ=> ((-2*Real.log 2)/(n:ℝ)-Real.sqrt (a*(n:ℝ))/(n:ℝ))-ε/2)
      atTop (𝓝 (0-0-ε/2)) :=
    ((tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).sub
      (sqrt_div_linear ha)).sub_const _
  have ht := (hF K).sub_const (ringFree Γ β K)
  have he : 0-0-ε/2 ≤ F K - ringFree Γ β K := by
    refine le_of_tendsto_of_tendsto hl ht ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),hcrop] with n hn hnS
    obtain ⟨S,hS,hp,hx,hr⟩ := hnS
    let ν := markedSite Γ β K
    let μ := iidPaths ν n
    let p := μ.real S
    have hp' : 0<p := (by norm_num : (0:ℝ)<1/2).trans_le hp
    have hpN : μ S ≠ 0 := by
      intro e
      have : p=0 := by simp [p,Measure.real,e]
      linarith only [hp',this]
    have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have hlP := projected_original_crop_floor ν hn β φ hφ hc S hS hpN hd hθ hs hx
    dsimp only at hlP
    rw [projected_variance_scale hn] at hlP
    simp only [Fintype.card_fin] at hlP
    have hlS : -Real.log 2 ≤ Real.log p := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num : (0:ℝ)<(2:ℝ)⁻¹) ((by norm_num : (2:ℝ)⁻¹=1/2) ▸ hp)
    have hBdiv : B/p≤2*B := by
      apply (div_le_iff₀ hp').mpr
      nlinarith only [mul_nonneg hB (sub_nonneg.mpr hp)]
    have hSqrt : Real.sqrt (4*(B/p)*(β^2*(n:ℝ)*(k:ℝ)^2))≤Real.sqrt (a*(n:ℝ)) := by
      apply Real.sqrt_le_sqrt
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBdiv (by norm_num))
        (by positivity : 0≤β^2*(n:ℝ)*(k:ℝ)^2)).trans_eq (by unfold a; ring)
    have hw := full_wick_ge_projected_crop μ hS hpN (projected_bond_tame hφ hc β)
      (original_site_field_tame β) (mul_nonneg hn'.le hε.le) hr
    have heq := corrected_total_on_marked_sites hg hb hn K
    change _ = (n:ℝ)*ringFree Γ β K +
      wickValue μ (fun _=>0) (fun e z=>rails β (joinRails z) e) at heq
    have hnp : -2*Real.log 2 - Real.sqrt (a*(n:ℝ)) -(n:ℝ)*ε/2 ≤
        (n:ℝ)*(correctedPressure n Γ β 1 K-ringFree Γ β K) := by
      unfold totalW at heq
      linarith only [hlP,hlS,hSqrt,hw,heq]
    have hA : (-2*Real.log 2)/(n:ℝ)-Real.sqrt (a*(n:ℝ))/(n:ℝ)-ε/2 =
        (-2*Real.log 2 - Real.sqrt (a*(n:ℝ)) -(n:ℝ)*ε/2)/(n:ℝ) := by field_simp
    rw [hA]
    exact (div_le_iff₀ hn').mpr (by linarith only [hnp])
  linarith only [he,hε]

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.corrected_limit_ring_upper
#print axioms SK.ProjectedOverlap.corrected_limit_ring_of_projected_crops
