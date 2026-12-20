module
public import SKR102LocalOptimizerRealization
public import SKCanonicalOriginalLower

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Micro
open scoped RealInnerProductSpace
namespace SK

variable {Γ β t : ℝ}

/-- Two tagged pins of the true tilted one-site law are invariant under
the exact amplitude/temperature rescaling, on the closed clock. -/
theorem r102_ring_cov_amp_scale (hg : 0≤Γ) (hb : 0<β) (ht : 0<t) (K : Kern)
    {y : ℝ×ℝ} (h1 : y.1∈Icc (0:ℝ) 1) (h2 : y.2∈Icc (0:ℝ) 1) :
    r102RingCov (Γ/t) (t*β) K y = r102RingCov Γ β K y := by
  let obs (x : Rail 1) := tile x y
  have m1 : Measurable (fun x : Rail 1=>unrollRail x y.1) :=
    Measurable.of_uncurry_right (f:=unrollRail) (y:=y.1) (unrollRail_joint 1)
  have m2 : Measurable (fun x : Rail 1=>unrollRail x y.2) :=
    Measurable.of_uncurry_right (f:=unrollRail) (y:=y.2) (unrollRail_joint 1)
  have mo : Measurable obs :=
    (measurable_of_finite (fun z : Cube 1 × Cube 1 => overlap z.1 z.2)).comp (m1.prodMk m2)
  have e (s : ℝ) (hs : 0≤s) (p : History 1) : obs (rail s p)=crossQ s p p y := by
    unfold obs tile
    rw [unrollRail_rail hs p h1,unrollRail_rail hs p h2]
    rfl
  have a (G b : ℝ) (h : 0<b) :
      r102RingCov G b K y =
        (∫ x, Real.exp (railMark K x)*obs x ∂(freeLoops 1 G b).map (rail b)) /
        (∫ x, Real.exp (railMark K x) ∂(freeLoops 1 G b).map (rail b)) := by
    unfold r102RingCov expoE
    change _ / freeLogZ 1 G b K = _
    have mObs : Measurable (fun x : Rail 1=>Real.exp (railMark K x)*obs x) :=
      (railMark_m K 1).exp.mul mo
    rw [free_push h,integral_map (rail_m b).aemeasurable mObs.aestronglyMeasurable]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun p=>?_
    change Real.exp (localMark b K p)*crossQ b p p y=
      Real.exp (railMark K (rail b p))*obs (rail b p)
    rw [e b h.le,railMark_eq h.le]
    rfl
  rw [a _ _ (mul_pos ht hb),a _ _ hb,free_time_scale hg hb ht]

theorem r102_amp_one_rescaled_eq (hg : 0≤Γ) (hb : 0<β) (ht : 0<t) :
    ampLimit (Γ/t) (t*β) 1=ampLimit Γ β t := by
  obtain ⟨D,d,_⟩ := amp_attains_upper hg hb ht
  have e : circleScale (t*β) 1=circleScale β t := by unfold circleScale; ring
  rw [amp_one (div_nonneg hg ht.le) (mul_pos ht hb) d,amp_contact hg hb ht d,ringField,ringField,e]

/-- Physical canonical pressure lower at the exact weaker original
amplitude. No continuity of the original disordered pressure is needed. -/
theorem r102_actual_amp_strict_ferromagnetic_lower (hg : 0<Γ) (hb : 0<β) (ht : 0<t) (C : Kern)
    (pos : ∀ᵐ y ∂clock2,0≤ringField β t C y)
    {d : ℝ} (d0 : 0≤d) (d1 : (t*β)*d<1)
    (hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β (ringField β t C) (x,y) ∂clock)≤d)
    (hc : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β (ringField β t C) (x,y) ∂clock)≤d) :
    ringFree Γ β (ringField β t C)-circleScale β t*‖C‖^2≤ampLimit Γ β t := by
  have ae : ∀ᵐ x ∂clock, x∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have S : circleScale (t*β) 1=circleScale β t := by unfold circleScale; ring
  have E : ringField (t*β) 1 C=ringField β t C := by simp only [ringField,S]
  have hR : ∀ᵐ x ∂clock,(∫ y,r102RingCov (Γ/t) (t*β) (ringField β t C) (x,y) ∂clock)≤d := by
    filter_upwards [ae,hr] with x hx a
    convert a using 1
    apply integral_congr_ae
    filter_upwards [ae] with y hy
    exact r102_ring_cov_amp_scale (y:=(x,y)) hg.le hb ht _ (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy)
  have hC : ∀ᵐ y ∂clock,(∫ x,r102RingCov (Γ/t) (t*β) (ringField β t C) (x,y) ∂clock)≤d := by
    filter_upwards [ae,hc] with y hy a
    convert a using 1
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    exact r102_ring_cov_amp_scale (y:=(x,y)) hg.le hb ht _ (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy)
  have a := ProjectedOverlap.actual_amp_one_strict_ferromagnetic_lower
    (div_pos hg ht) (mul_pos ht hb) C (by simpa only [E] using pos) d0 d1
    (by simpa only [E] using hR) (by simpa only [E] using hC)
  rw [E,S,ring_scale hg.le hb ht,r102_amp_one_rescaled_eq hg.le hb ht] at a
  exact a

/-- Exact original optimizer realization at every weaker parameter t
where a genuine optimizer enters the strictly curved physical basin.
The physical trial lower is supplied by the proved original projected
overlap route, not assumed. -/
theorem r102_local_actual_canonical_optimizer (hg : 0<Γ) (hb : 0<β)
    (ht : 0<t) (hle : t≤1) (C : Kern)
    (fixed : ringFixed Γ β (ringField β t C) C)
    (pos : ∀ᵐ y ∂clock2,0≤ringField β t C y)
    {χ : ℝ} {c : ℝ→ℝ} (pc : Function.Periodic c β) (cn : ∀u,0≤c u) (χ0 : 0≤χ) (χ1 : χ<1)
    (mass : (∫ u in 0..β,c u)≤χ)
    (base : ∀ y : ℝ×ℝ, y.1∈Icc (0:ℝ) 1 → y.2∈Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β t C) y=r102CircleDyad β c y) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ Y ∈ ampCenters Γ β t, ‖ringField β t Y-ringField β t C‖<ρ →
      Y=C ∧ C∈ampCenters Γ β t ∧
      ampLimit Γ β t=ringFree Γ β (ringField β t C)-circleScale β t*‖C‖^2 := by
  let d := χ/β
  have deq : (t*β)*d=t*χ := by dsimp [d]; field_simp [hb.ne']
  have d1 : (t*β)*d<1 := by rw [deq]; exact (mul_le_of_le_one_left χ0 hle).trans_lt χ1
  have ae : ∀ᵐ x ∂clock, x∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β (ringField β t C) (x,y) ∂clock)≤d := by
    filter_upwards [ae] with x hx
    rw [show (∫ y,r102RingCov Γ β (ringField β t C) (x,y) ∂clock)=
      ∫ y,r102CircleDyad β c (x,y) ∂clock by
      apply integral_congr_ae
      filter_upwards [ae] with y hy
      exact base (x,y) (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy)]
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm,r102_circle_row_mass hb pc]
    exact mass
  have hc : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β (ringField β t C) (x,y) ∂clock)≤d := by
    filter_upwards [ae] with y hy
    rw [show (∫ x,r102RingCov Γ β (ringField β t C) (x,y) ∂clock)=
      ∫ x,r102CircleDyad β c (x,y) ∂clock by
      apply integral_congr_ae
      filter_upwards [ae] with x hx
      exact base (x,y) (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy)]
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm,r102_circle_col_mass hb pc]
    exact mass
  exact r102_local_canonical_optimizer_of_strict_ring hg hb ht hle C fixed pos pc cn χ0 χ1 mass base
    (r102_actual_amp_strict_ferromagnetic_lower hg hb ht C pos (div_nonneg χ0 hb.le) d1 hr hc)

end SK
end
end
#print axioms SK.r102_ring_cov_amp_scale
#print axioms SK.r102_amp_one_rescaled_eq
#print axioms SK.r102_actual_amp_strict_ferromagnetic_lower
#print axioms SK.r102_local_actual_canonical_optimizer
