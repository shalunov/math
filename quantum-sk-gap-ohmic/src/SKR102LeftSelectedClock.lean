module

public import SKR102GenuineLeftContact

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped Classical ENNReal Topology

namespace SK

variable {Γ β t : ℝ} {D Y : Kern}

/-- Identify the selected covariance's actual clock rows and columns
using the verified pressure contact and the stationary center it
represents. Ordinary susceptibility includes the full physical β. -/
theorem r102_original_clock_masses_from_selected_periodic_contact
    (hg : 0≤Γ) (hb : 0<β)
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (touch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D))
    {c : ℝ→ℝ} (hPeriod : Function.Periodic c β) (hD : D=ᵐ[clock2] r102CircleDyad β c) :
    (∀ᵐ x ∂clock, β*(∫ z,r102RingCov Γ β (ringField β 1 D) (x,z) ∂clock)=∫ s in 0..β,c s) ∧
    (∀ᵐ z ∂clock, β*(∫ x,r102RingCov Γ β (ringField β 1 D) (x,z) ∂clock)=∫ s in 0..β,c s) := by
  have f := r102_original_base_map_from_touch hg hb d touch
  have h := r102_canonical_map_ae hg hb 1 D
  rw [f] at h
  have e := Measure.ae_ae_of_ae_prod (h.symm.trans hD)
  have hr : ∀ᵐ x ∂clock, β*(∫ z,r102RingCov Γ β (ringField β 1 D) (x,z) ∂clock)=∫ s in 0..β,c s := by
    filter_upwards [e] with x hx
    rw [integral_congr_ae hx,r102_circle_row_mass hb hPeriod x]
  refine ⟨hr,hr.mono fun z hz=>?_⟩
  have eq (x : ℝ) : r102RingCov Γ β (ringField β 1 D) (x,z)=
      r102RingCov Γ β (ringField β 1 D) (z,x) :=
    r102_ring_cov_symmetric Γ β (ringField β 1 D) (z,x)
  simp_rw [eq]
  exact hz

/-- Feed the genuine zero-mark selected contact at the actual weaker
parameters into the left client. Its observed ordinary susceptibility
∫ k ≤ 1 is exactly the needed column cap, not a replacement law. -/
theorem r102_original_left_contact_of_rescaled_selected_clock
    (hg : 0≤Γ) (hb : 0<β) (ht : 0<t)
    (d : Y∈optimizerSet (t*β) (physicalF (Γ/t) (t*β)) 0)
    (touch : ringFree (Γ/t) (t*β) (ringField (t*β) 1 Y)≤
      physicalF (Γ/t) (t*β) (ringField (t*β) 1 Y))
    {k : ℝ→ℝ} (hp : Function.Periodic k (t*β)) (hk : ∀ u,0≤k u)
    (Ylag : Y=ᵐ[clock2] r102CircleDyad (t*β) k)
    (mass : (∫ s in 0..t*β,k s)≤1) :
    OriginalR102LeftRescaledContact Γ β t Y :=
  ⟨d,touch,Ylag.mono (fun _ e=>e ▸ hk _),
    (r102_original_clock_masses_from_selected_periodic_contact
      (div_nonneg hg ht.le) (mul_pos ht hb) d touch hp Ylag).2.mono
        (fun _ e=>e.trans_le mass)⟩

/-- Source-facing entry to the left-amplitude field in the original
signed-step selection interface. The base is the same D with the
actual normalized periodic circle, not a minimizer chosen after
examining a shifted amplitude. -/
theorem r102_original_actual_left_quadratic_from_selected_contacts
    (hg : 0<Γ) (hb : 0<β)
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (touch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D))
    {c : ℝ→ℝ} (hPeriod : Function.Periodic c β) (hNonneg : ∀ s,0≤c s)
    (hD : D=ᵐ[clock2] r102CircleDyad β c) (strict : (∫ s in 0..β,c s)<1)
    (left : ∃ᶠ t in 𝓝[<] (1:ℝ),∃ Y : Kern,OriginalR102LeftRescaledContact Γ β t Y) :
    ActualLeftFieldQuadratic Γ β D := by
  have χ0 : 0≤∫ s in 0..β,c s :=
    intervalIntegral.integral_nonneg hb.le (fun s _=>hNonneg s)
  have hRows := r102_original_clock_masses_from_selected_periodic_contact hg.le hb d touch hPeriod hD
  exact r102_original_actual_left_quadratic_of_frequent_rescaled_contact hg hb χ0 strict d touch
    (hD.mono (fun _ e=>e ▸ hNonneg _)) (hRows.1.mono fun _ e=>e.le) left

/-- Genuine unmarked scalar contact with the same physically stationary
diagonal and strict ordinary row susceptibility. This is the output to
take from actual last-gap/zero-mark recovery, not a stationary trial. -/
structure OriginalR102StrictStationaryContact (Γ β : ℝ) (D : Kern) : Prop where
  optimizer : D∈optimizerSet β (physicalF Γ β) 0
  touch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D)
  strict_profile : ∃ c : ℝ→ℝ, Function.Periodic c β ∧ (∀ s,0≤c s) ∧
    D=ᵐ[clock2] r102CircleDyad β c ∧ (∫ s in 0..β,c s)<1

/-- The source's genuine strict selected-contact result at each higher
field supplies the exact left-amplitude client at the same chosen D.
Only a fixed physical β is varied through the exact rescaling identity:
each t<1 uses a higher transverse field Γ/t and a positive tβ, so no
extra family continuity, shared branch, right probe, or basin
selection premise is introduced. -/
theorem r102_original_actual_left_quadratic_from_higher_field_contact
    (hg : 0<Γ) (hb : 0<β)
    (base : OriginalR102StrictStationaryContact Γ β D)
    (family : ∀ r : ℝ, Γ<r → ∀ b : ℝ, 0<b → ∃ Y : Kern, OriginalR102StrictStationaryContact r b Y) :
    ActualLeftFieldQuadratic Γ β D := by
  obtain ⟨c,pc,nc,hd,hχ⟩ := base.strict_profile
  apply r102_original_actual_left_quadratic_from_selected_contacts
    hg hb base.optimizer base.touch pc nc hd hχ
  have pos : ∀ᶠ t in 𝓝[<] (1:ℝ),0<t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  apply Eventually.frequently
  filter_upwards [pos,eventually_mem_nhdsWithin] with t ht ht1
  change t<1 at ht1
  have hr : Γ<Γ/t := (lt_div_iff₀ ht).mpr (by
    nlinarith only [mul_pos hg (sub_pos.mpr ht1)])
  obtain ⟨Y,y⟩ := family _ hr _ (mul_pos ht hb)
  obtain ⟨k,pk,nk,hY,hk⟩ := y.strict_profile
  exact ⟨Y,r102_original_left_contact_of_rescaled_selected_clock hg.le hb ht
    y.optimizer y.touch pk nk hY hk.le⟩

end SK

#print axioms SK.r102_original_clock_masses_from_selected_periodic_contact
#print axioms SK.r102_original_left_contact_of_rescaled_selected_clock
#print axioms SK.r102_original_actual_left_quadratic_from_selected_contacts
#print axioms SK.r102_original_actual_left_quadratic_from_higher_field_contact
