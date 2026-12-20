module

public import SKFockPhysicalCalendarCubic
public import SKOriginalCommonRatePRing

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set Finset
open scoped BigOperators ENNReal

variable {J : Type*} [Fintype J]

/-- The sign of one original Hamiltonian Z insertion. It is opposite to
the convention used for one Marked.signP; the two-pin product alone does
not determine this sign. -/
theorem original_physical_sign_eq_neg_source (s : Bool) :
    physicalSpinSign s=-(Marked.sg s) := by
  cases s <;> norm_num [physicalSpinSign,Marked.sg]

private theorem loopGreen_beta_reflection (Ω β t : ℝ) :
    loopGreen Ω β (β-t)=loopGreen Ω β t := by
  unfold loopGreen
  rw [show Ω*(β-t-β/2)=-(Ω*(t-β/2)) by ring,Real.cosh_neg]

/-- Direct one-root analogue of the checked two-cell action: the actual
continuously driven covariance in one cell uses the literal folded
physical oscillator covariance from that cell to the global time origin. -/
theorem actual_folded_root_cell_integral {Ω : ℝ} (hΩ : 0<Ω) (g : ℝ) {n : ℕ}
    (d : Fin (n+1)→ℝ) (hd : ∀ i,0<d i) (i : Fin (n+1)) :
    (2*Ω*g^2)*actualEndpointContinuousCovariance Ω d i 0 =
      ∫ t in actualOpenClockCell d i,(g^2)*SKFock.periodicOsc Ω (∑ z,d z) t := by
  let β := ∑ z,d z
  have hβ : 0<β := Finset.sum_pos (fun z _=>hd z) Finset.univ_nonempty
  have hr : ringCellStart d 0=0 := (actualRootedPeriodicClock d 0).start
  have hC (t : ℝ) (ht : t∈Icc (0:ℝ) (d i)) :
      (2*Ω*g^2)*(if i=0 then loopGreen Ω β t else
        loopGreen Ω β (actualRootedTime d i 0-t)) =
      g^2*SKFock.periodicOsc Ω β (ringCellStart d i+t) := by
    by_cases hi : i=0
    · subst i
      rw [if_pos rfl,hr,zero_add]
      have hl : d 0≤β := Finset.single_le_sum (s:=Finset.univ)
        (fun k _=>(hd k).le) (Finset.mem_univ 0)
      exact SKFock.actual_mehler_folded_on_clock hΩ hβ t g ⟨ht.1,ht.2.trans hl⟩
    · rw [if_neg hi]
      have hOpp := actualRootedTime_opposite d hi
      change actualRootedTime d i 0+ringCellStart d i=β at hOpp
      have ha := actual_disjoint_continuous_root_lift d (fun j=>(hd j).le)
        hi ht (show (0:ℝ)∈Icc (0:ℝ) (d 0) from ⟨le_rfl,(hd 0).le⟩)
      rw [add_zero] at ha
      have he : actualRootedTime d i 0-t=β-(ringCellStart d i+t) := by linarith
      rw [he] at ha
      have harg : ringCellStart d i+t∈Icc (0:ℝ) β := ⟨by linarith [ha.2],by linarith [ha.1]⟩
      rw [he,loopGreen_beta_reflection]
      exact SKFock.actual_mehler_folded_on_clock hΩ hβ _ g harg
  have hCov : actualEndpointContinuousCovariance Ω d i 0 =
      ∫ t in 0..d i,if i=0 then loopGreen Ω β t
        else loopGreen Ω β (actualRootedTime d i 0-t) := by
    by_cases hi : i=0 <;> simp only [actualEndpointContinuousCovariance,hi,if_true,if_false,β]
  rw [hCov,←intervalIntegral.integral_const_mul]
  have hpr : (∫ t in 0..d i,(2*Ω*g^2)*(if i=0 then loopGreen Ω β t else
        loopGreen Ω β (actualRootedTime d i 0-t))) =
        ∫ t in 0..d i,g^2*SKFock.periodicOsc Ω β (ringCellStart d i+t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hC t (by simpa only [uIcc_of_le (hd i).le] using ht)
  rw [hpr]
  rw [intervalIntegral.integral_comp_add_left
    (f:=fun t=>g^2*SKFock.periodicOsc Ω β t) (ringCellStart d i),add_zero]
  rw [intervalIntegral.integral_of_le
    (show ringCellStart d i≤ringCellStart d i+d i by linarith [hd i])]
  rw [integral_Ioc_eq_integral_Ioo]
  rfl

/-- The true continuously weighted one-root common-clock force in the
source sign convention, over the verified uncentered same physical ring. -/
def originalSourceLinearForce (β : ℝ) (K : ℝ→ℝ) (y : Marked.PathP) : ℝ :=
  ∫ t in Icc (0:ℝ) β,K t*Marked.signP y t

theorem originalSourceLinearForce_measurable (β : ℝ) {K : ℝ→ℝ} (hK : Measurable K) :
    Measurable (originalSourceLinearForce β K) := by
  unfold originalSourceLinearForce
  have h : Measurable (fun p : Marked.PathP×ℝ=>K p.2*Marked.signP p.1 p.2) :=
    (hK.comp measurable_snd).mul (Marked.signJointP Marked.proofGridP)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The literal original Gaussian conditional field has mean +F_source
on the exact same ordered common-ring path. This is not merely a
two-spin sign calculation; both the single physical sign and its minus
source-drive factor occur explicitly. -/
theorem actual_calendar_root_field_matches_source {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (g : J→ℝ) {n : ℕ} {β : ℝ} (hβ : 0<β) (s : Bool)
    (a : Fin n→ℝ) (ha : a∈strictAbsoluteCalendar n β) :
    let d := absoluteCalendarGaps n β a
    actualCalendarResponseField Ω g d (fun i=>physicalSpinSign (spinAfter s i)) 0 =
      -originalSourceLinearForce β (originalFoldedBath Ω g β) (physicalAbsoluteClockPath s a) := by
  let d := absoluteCalendarGaps n β a
  let K := originalFoldedBath Ω g β
  let y := physicalAbsoluteClockPath s a
  have hd : ∀ i,0<d i := absoluteCalendarGaps_pos n hβ ha
  have hsum : (∑ i,d i)=β := absoluteCalendarGaps_total n β a
  let ν (i : Fin (n+1)) := (volume : Measure ℝ).restrict (actualOpenClockCell d i)
  have hν : (volume : Measure ℝ).restrict (Icc 0 β)=∑ i,ν i := by
    rw [←hsum]
    exact actualClockCell_measure_partition d (fun i=>(hd i).le)
  have hCell (i : Fin (n+1)) :
      ∀ᵐ t ∂ν i, K t*Marked.signP y t=-(physicalSpinSign (spinAfter s i)) * K t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (actualOpenClockCell d i) from measurableSet_Ioo)]
      with t ht
    change K t*Marked.sg (Marked.bitP (physicalAbsoluteClockPath s a) t)=_
    rw [physicalAbsoluteClockPath_on_actual_cell ha s i ht,original_physical_sign_eq_neg_source]
    ring
  have hK : Continuous K := original_foldedBath_continuous hΩ g hβ
  have hKi (i : Fin (n+1)) : Integrable K (ν i) :=
    hK.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hKi' (i : Fin (n+1)) : Integrable (fun t=>K t*Marked.signP y t) (ν i) :=
    ((hKi i).const_mul _).congr (Filter.EventuallyEq.symm (hCell i))
  have hMass (i : Fin (n+1)) : ∑ j,(actualCalendarForceCoefficient Ω g j)^2*
      actualEndpointContinuousCovariance (Ω j) d i 0=∫ t,K t ∂ν i := by
    unfold K originalFoldedBath
    rw [integral_finsetSum Finset.univ]
    · apply Finset.sum_congr rfl
      intro j _
      rw [actualCalendarForceCoefficient,mul_pow,
        Real.sq_sqrt (mul_nonneg (by norm_num) (hΩ j).le),mul_comm ((g j)^2)]
      simpa only [ν,hsum] using actual_folded_root_cell_integral (hΩ j) (g j) d hd i
    · intro j _
      have hUnit := original_foldedBath_continuous (J:=Unit) (Ω:=fun _=>Ω j)
        (fun _=>hΩ j) (fun _=>1) hβ
      have heq : originalFoldedBath (fun _ : Unit=>Ω j) (fun _=>1) β=SKFock.periodicOsc (Ω j) β := by
        funext t
        simp [originalFoldedBath]
      rw [heq] at hUnit
      have hj : Continuous (fun t=> (g j)^2*SKFock.periodicOsc (Ω j) β t) := hUnit.const_mul _
      exact hj.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change (∑ i : Fin (n+1),physicalSpinSign (spinAfter s i)*(∑ j,(actualCalendarForceCoefficient Ω g j)^2*
    actualEndpointContinuousCovariance (Ω j) d i 0))=
      -(∫ t,K t*Marked.signP y t ∂volume.restrict (Icc 0 β))
  rw [hν,integral_finsetSum_measure (fun i _=>hKi' i)]
  simp_rw [hMass]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_congr_ae (hCell i),integral_const_mul]
  ring

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_physical_sign_eq_neg_source
#print axioms SK.PhysicalRenewal.Mehl.actual_calendar_root_field_matches_source
