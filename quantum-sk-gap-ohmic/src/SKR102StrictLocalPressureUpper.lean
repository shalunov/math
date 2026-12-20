module
public import SKR102StrictBaseVariance
public import SKActualAmpOptimizerClusters

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SK

variable {Γ β χ : ℝ} {D : Kern} {c : ℝ→ℝ}

/-- On a true strict ring point, the physical Wick ceiling has local
quadratic curvature strictly less than the variational penalty.
No formal assumption of a dyad susceptibility bound remains. -/
theorem r102_actual_strict_ring_growth_at_touch (hg : 0<Γ) (hb : 0<β)
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (touch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D))
    (pos : ∀ᵐ y ∂clock2,0≤ringField β 1 D y)
    (pc : Function.Periodic c β) (cn : ∀u,0≤c u) (χ0 : 0≤χ) (χ1 : χ<1)
    (mass : (∫ u in 0..β,c u)≤χ)
    (base : ∀ y : ℝ×ℝ, y.1∈Icc (0:ℝ) 1 → y.2∈Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y=r102CircleDyad β c y) :
    ∃ ρ κ : ℝ, 0<ρ ∧ 0≤κ ∧ β^2*κ<1 ∧ ∀ Y : Kern, ‖Y-ringField β 1 D‖<ρ →
      ringFree Γ β Y≤ringFree Γ β (ringField β 1 D)+inner ℝ (Y-ringField β 1 D) D+
        κ*‖Y-ringField β 1 D‖^2 := by
  have e : shiftedMark (β^2/4) 0 D = ringField β 1 D := by simp [shiftedMark,ringField,circleScale]
  have fixed := ring_at_contact hg.le hb (K:=0) d (by simpa only [e] using touch)
  rw [e] at fixed
  have v := r102_strict_ring_dyad_variance hg hb (ringField β 1 D) pos pc cn χ0 mass base
  have q : β^2*(2*(χ/β)^2/2)=χ^2 := by field_simp [hb.ne']
  apply r102_ring_local_growth_of_strict_variance hg.le hb (by positivity) _ v fixed
  rw [q]
  simpa using pow_lt_pow_left₀ χ1 χ0 (n:=2) (by decide)

theorem r102_genuine_amp_pressure_upper_of_field_growth (hg : 0≤Γ) (hb : 0<β)
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (touch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D))
    {t κ : ℝ} {Y : Kern} (ht : 0<t) (y : Y∈ampCenters Γ β t)
    (growth : ringFree Γ β (ringField β t Y) ≤ ringFree Γ β (ringField β 1 D) +
      inner ℝ (ringField β t Y-ringField β 1 D) D + κ*‖ringField β t Y-ringField β 1 D‖^2) :
    ampLimit Γ β t≤ampLimit Γ β 1+(circleScale β t-circleScale β 1)*‖D‖^2+
      κ*‖ringField β t Y-ringField β 1 D‖^2 := by
  have f := amplitude_upper hg hb ht y
  have w := mul_nonneg (show 0≤circleScale β t by unfold circleScale; positivity)
    (sq_nonneg ‖Y-D‖)
  rw [norm_sub_sq_real] at w
  rw [inner_sub_left,show inner ℝ (ringField β t Y) D=
      2*circleScale β t*inner ℝ Y D from real_inner_smul_left ..,
    show inner ℝ (ringField β 1 D) D=2*circleScale β 1*‖D‖^2 by
      rw [ringField,real_inner_smul_left,real_inner_self_eq_norm_sq]] at growth
  rw [amp_one hg hb d]
  linarith only [f,w,growth,touch]

/-- A genuine (possibly nonstationary) optimizing field that enters the
strict basin yields a true upper of order (1-t)^2. The theorem does not
infer that the nearby canonical branch is an optimizer. -/
theorem r102_actual_local_upper_at_strict_base (hg : 0<Γ) (hb : 0<β)
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (touch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D))
    (pos : ∀ᵐ y ∂clock2,0≤ringField β 1 D y)
    (pc : Function.Periodic c β) (cn : ∀u,0≤c u) (χ0 : 0≤χ) (χ1 : χ<1)
    (mass : (∫ u in 0..β,c u)≤χ)
    (base : ∀ y : ℝ×ℝ, y.1∈Icc (0:ℝ) 1 → y.2∈Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y=r102CircleDyad β c y) :
    ∃ ρ M : ℝ, 0<ρ ∧ 0≤M ∧ ∀ t : ℝ, 0<t → t≤1 →
      (∃ Y ∈ ampCenters Γ β t, ‖ringField β t Y-ringField β 1 D‖<ρ) →
        ampLimit Γ β t≤ampLimit Γ β 1+(circleScale β t-circleScale β 1)*‖D‖^2+M*(1-t)^2 := by
  obtain ⟨ρ,κ,rp,k0,ks,growth⟩ :=
    r102_actual_strict_ring_growth_at_touch hg hb d touch pos pc cn χ0 χ1 mass base
  let L := 2*β^2*‖D‖/(1-β^2*κ)
  refine ⟨ρ,κ*L^2,rp,mul_nonneg k0 (sq_nonneg _),?_⟩
  rintro t ht hle ⟨Y,y,a⟩
  have g := growth _ a
  have m := weaker_amp_field_rate_of_ring_growth hg.le hb ht hle y touch k0 ks g
  change ‖ringField β t Y-ringField β 1 D‖≤L*(1-t) at m
  have m2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) m 2) k0
  rw [mul_pow] at m2
  exact (r102_genuine_amp_pressure_upper_of_field_growth hg.le hb d touch ht y g).trans
    (by linarith only [m2])

/-- A distinct sufficient route to the full left gate: no nearby
stationarity premise, if uniqueness of the true base optimizer is known. -/
theorem r102_actual_left_of_strict_and_unique_base (hg : 0<Γ) (hb : 0<β)
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (uniq : ∀ Y∈optimizerSet β (physicalF Γ β) 0,Y=D)
    (touch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D))
    (pos : ∀ᵐ y ∂clock2,0≤ringField β 1 D y)
    (pc : Function.Periodic c β) (cn : ∀u,0≤c u) (χ0 : 0≤χ) (χ1 : χ<1)
    (mass : (∫ u in 0..β,c u)≤χ)
    (base : ∀ y : ℝ×ℝ, y.1∈Icc (0:ℝ) 1 → y.2∈Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β 1 D) y=r102CircleDyad β c y) :
    ActualLeftFieldQuadratic Γ β D := by
  obtain ⟨ρ,κ,rp,k0,ks,g⟩ :=
    r102_actual_strict_ring_growth_at_touch hg hb d touch pos pc cn χ0 χ1 mass base
  exact actual_left_field_quadratic_of_unique_local_growth hg.le hb uniq touch k0 ks rp g

end SK
end
end
#print axioms SK.r102_actual_strict_ring_growth_at_touch
#print axioms SK.r102_genuine_amp_pressure_upper_of_field_growth
#print axioms SK.r102_actual_local_upper_at_strict_base
#print axioms SK.r102_actual_left_of_strict_and_unique_base
