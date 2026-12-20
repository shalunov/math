module

public import SKFockThermalCutoffStability
public import SKActualRingNonnegative

@[expose] public section

namespace SK.ActualTerminal

open Filter MeasureTheory Set
open scoped Topology

theorem cutoff_ring_profile_order {Γ β : ℝ} (hg : 0 < Γ) (hb : 0 < β)
    {J L : Kern} {bathHigh bathLow gHigh gLow : ℝ → ℝ}
    (high : PhysicalCutoffRing Γ β J bathHigh gHigh)
    (low : PhysicalCutoffRing Γ β L bathLow gLow)
    (ord : ∀ t, bathLow t ≤ bathHigh t) {t : ℝ} (ht : t ∈ Icc 0 β) :
    0≤gLow t ∧ gLow t≤gHigh t := by
  have hL : ∀ᵐ z ∂clock2, 0≤L z := low.bath_rep.mono fun z hz => hz.symm ▸ low.bath_nonneg _
  have hLJ : ∀ᵐ z ∂clock2, L z≤J z := by
    filter_upwards [low.bath_rep,high.bath_rep] with z hl hj
    rw [hl,hj]
    exact ord _
  have hMarkL : ∀ᵐ z ∂clock2, 0≤r102OrdinaryMark β L z :=
    r102_ordinary_mark_nonnegative β hL
  have hMarkLJ : ∀ᵐ z ∂clock2, r102OrdinaryMark β L z≤r102OrdinaryMark β J z := by
    filter_upwards [hLJ,Lp.coeFn_smul (β^2/2) L,Lp.coeFn_smul (β^2/2) J] with z a l j
    change r102OrdinaryMark β L z=(β^2/2)*L z at l
    change r102OrdinaryMark β J z=(β^2/2)*J z at j
    rw [l,j]
    exact mul_le_mul_of_nonneg_left a (by positivity)
  let x := t/β
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hb.le,(div_le_one hb).mpr ht.2⟩
  have hz : (0:ℝ)∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hl := low.feynman_kac (x,0) hx hz
  have hh := high.feynman_kac (x,0) hx hz
  have he (f : ℝ → ℝ) : r102CircleDyad β f (x,0)=f t := by
    unfold r102CircleDyad
    rw [show β*(x-0)=t by dsimp [x]; rw [sub_zero,mul_comm]; field_simp]
  rw [he] at hl hh
  have h0 := actual_ring_cov_nonnegative hg hb _ hMarkL hx hz
  have h1 := r102_ring_cov_monotone hg hb hMarkL hMarkLJ hx hz
  rw [hl,hh] at h1
  rw [hl] at h0
  exact ⟨h0, h1⟩

theorem cutoff_ring_susceptibility_order {Γ β : ℝ} (hg : 0 < Γ) (hb : 0 < β)
    {J L : Kern} {bathHigh bathLow gHigh gLow : ℝ → ℝ}
    (high : PhysicalCutoffRing Γ β J bathHigh gHigh)
    (low : PhysicalCutoffRing Γ β L bathLow gLow)
    (ord : ∀ t, bathLow t ≤ bathHigh t) :
    0≤(∫ t in 0..β, gLow t) ∧ (∫ t in 0..β, gLow t)≤∫ t in 0..β, gHigh t := by
  refine ⟨intervalIntegral.integral_nonneg hb.le
    (fun _ ht => (cutoff_ring_profile_order hg hb high low ord ht).1),?_⟩
  rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb.le]
  have integrable (g : ℝ → ℝ) (hm : Measurable g) (hbound : ∀ t, |g t|≤1) :
      IntegrableOn g (Ioc 0 β) volume :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun t => hbound t)
  apply integral_mono_ae (integrable gLow low.correl_meas low.correl_bound)
    (integrable gHigh high.correl_meas high.correl_bound)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact (cutoff_ring_profile_order hg hb high low ord (Ioc_subset_Icc_self ht)).2

end SK.ActualTerminal

#print axioms SK.ActualTerminal.cutoff_ring_profile_order
#print axioms SK.ActualTerminal.cutoff_ring_susceptibility_order
