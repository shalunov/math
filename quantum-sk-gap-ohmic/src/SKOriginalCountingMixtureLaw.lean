module

public import SKOriginalPoissonFiniteCut
public import DLRPrior

@[expose] public section


-- SOURCE SEGMENT SKOriginalClockOnRatePPathSpace


noncomputable section
open Set MeasureTheory Filter Topology Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

theorem physicalClockSpinAt_measurable_time {n : ℕ} (s : Bool) (d : Fin n→ℝ) :
    Measurable (physicalClockSpinAt s d) := by
  have hc : Measurable (physicalClockJumpCount d) := by
    unfold physicalClockJumpCount
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const
  exact (show Measurable (spinAfter s) from Measurable.of_discrete).comp hc

theorem physicalClockSpinAt_measurable_clock {n : ℕ} (s : Bool) (t : ℝ) :
    Measurable (fun d : Fin n→ℝ => physicalClockSpinAt s d t) := by
  have hc : Measurable (fun d : Fin n→ℝ => physicalClockJumpCount d t) := by
    unfold physicalClockJumpCount
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.ite (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const
  exact (show Measurable (spinAfter s) from Measurable.of_discrete).comp hc

private theorem physicalClockSpinAt_eq_of_all_thresholds {n : ℕ} (s : Bool) (d : Fin n→ℝ)
    {u v : ℝ} (h : ∀ i,d i≤u ↔ d i≤v) :
    physicalClockSpinAt s d u=physicalClockSpinAt s d v := by
  unfold physicalClockSpinAt physicalClockJumpCount
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact if_congr (h i) rfl rfl

theorem physicalClockSpinAt_right_continuous {n : ℕ} (s : Bool) (d : Fin n→ℝ) (u : ℝ) :
    ContinuousWithinAt (physicalClockSpinAt s d) (Ici u) u := by
  have h (i : Fin n) : ∀ᶠ v in 𝓝[Ici u] u, d i≤u ↔ d i≤v := by
    by_cases hi : d i≤u
    · filter_upwards [self_mem_nhdsWithin (s:=Ici u) (a:=u)] with v hv
      exact ⟨fun _ => hi.trans hv,fun _=>hi⟩
    · have hi' : u<d i := lt_of_not_ge hi
      have hev : ∀ᶠ v in 𝓝[Ici u] u,v<d i :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hi')
      filter_upwards [hev] with v hv
      exact iff_of_false hi (not_le.mpr hv)
  unfold ContinuousWithinAt
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_all.mpr h] with v hv
  exact physicalClockSpinAt_eq_of_all_thresholds s d hv

theorem physicalClockSpinAt_continuous_off_jumps {n : ℕ} (s : Bool) (d : Fin n→ℝ)
    {u : ℝ} (hu : u∉Set.range d) : ContinuousAt (physicalClockSpinAt s d) u := by
  have h (i : Fin n) : ∀ᶠ v in 𝓝 u,d i≤u ↔ d i≤v := by
    have hi : d i≠u := fun hh=>hu ⟨i,hh⟩
    rcases lt_or_gt_of_ne hi with hlt|hgt
    · filter_upwards [eventually_gt_nhds hlt] with v hv
      exact iff_of_true hlt.le hv.le
    · filter_upwards [eventually_lt_nhds hgt] with v hv
      exact iff_of_false (not_le.mpr hgt) (not_le.mpr hv)
  unfold ContinuousAt
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_all.mpr h] with v hv
  exact physicalClockSpinAt_eq_of_all_thresholds s d hv

/-- The actual finite calendar is an element of precisely the source
cadlag-from-the-right measurable spin-path space. No new path type
or regularity assumption is used to express the physical trace. -/
def physicalAbsoluteClockPath {n : ℕ} (s : Bool) (d : Fin n→ℝ) : Marked.PathP := by
  have hs : {u | ¬ContinuousAt (physicalClockSpinAt s d) u} ⊆ Set.range d := by
    intro u hu
    by_contra hn
    exact hu (physicalClockSpinAt_continuous_off_jumps s d hn)
  exact ⟨physicalClockSpinAt s d,physicalClockSpinAt_measurable_time s d,
    (Set.finite_range d).countable.mono hs,physicalClockSpinAt_right_continuous s d⟩

theorem physicalAbsoluteClockPath_measurable (n : ℕ) (s : Bool) :
    Measurable (physicalAbsoluteClockPath (n:=n) s) :=
  (Measurable.of_eval (physicalClockSpinAt_measurable_clock (n:=n) s)).subtype_mk

theorem physicalAbsoluteClockPath_bit {n : ℕ} (s : Bool) (d : Fin n→ℝ) (t : ℝ) :
    Marked.bitP (physicalAbsoluteClockPath s d) t=physicalClockSpinAt s d t := rfl

theorem physicalAbsoluteClockPath_initial {n : ℕ} (s : Bool) (d : Fin n→ℝ) {β : ℝ}
    (hd : d∈strictAbsoluteCalendar n β) :
    Marked.bitP (physicalAbsoluteClockPath s d) 0=s := by
  have h (i : Fin n) : ¬d i≤0 := not_le.mpr
    (((strictAbsoluteCalendar_iff n β d).mp hd).1 i).1
  simp [physicalAbsoluteClockPath_bit,physicalClockSpinAt,physicalClockJumpCount,h,spinAfter]

theorem physicalAbsoluteClockPath_final {n : ℕ} (s : Bool) (d : Fin n→ℝ) {β : ℝ}
    (hd : d∈strictAbsoluteCalendar n β) :
    Marked.bitP (physicalAbsoluteClockPath s d) β=spinAfter s n := by
  have h (i : Fin n) : d i≤β := (((strictAbsoluteCalendar_iff n β d).mp hd).1 i).2.le
  simp [physicalAbsoluteClockPath_bit,physicalClockSpinAt,physicalClockJumpCount,h]

#print axioms physicalAbsoluteClockPath_measurable
#print axioms physicalAbsoluteClockPath_initial
#print axioms physicalAbsoluteClockPath_final

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKAbsoluteClockPartitionsLIntegral


noncomputable section
open Set MeasureTheory Filter Finset
open scoped BigOperators ENNReal

namespace SK.PhysicalRenewal.Mehl

def absoluteCalendarBoundaryCell (n : ℕ) (τ : ℝ) (k : ℕ) : Set (Fin n→ℝ) :=
  {d | AbsoluteClockCutBoundary d τ k}

theorem absoluteCalendarBoundaryCell_measurable (n : ℕ) (τ : ℝ) (k : ℕ) :
    MeasurableSet (absoluteCalendarBoundaryCell n τ k) := by
  by_cases hk : k≤n
  · have hE : absoluteCalendarBoundaryCell n τ k =
        (⋂ i : Fin n,if i.val < k then {d : Fin n→ℝ | d i<τ} else univ) ∩
        (⋂ i : Fin n,if k ≤ i.val then {d : Fin n→ℝ | τ<d i} else univ) := by
      ext d
      simp only [absoluteCalendarBoundaryCell,AbsoluteClockCutBoundary,Set.mem_ofPred_eq,
        hk,true_and,mem_inter_iff,mem_iInter]
      have h₁ (i : Fin n) : d∈(if i.val < k then {d : Fin n→ℝ | d i<τ} else univ) ↔
          i.val < k → d i<τ := by by_cases hi : i.val<k <;> simp [hi]
      have h₂ (i : Fin n) : d∈(if k ≤ i.val then {d : Fin n→ℝ | τ<d i} else univ) ↔
          k ≤ i.val → τ<d i := by by_cases hi : k ≤ i.val <;> simp [hi]
      simp_rw [h₁,h₂]
    rw [hE]
    refine (MeasurableSet.iInter (fun i=>?_)).inter (MeasurableSet.iInter (fun i=>?_))
    · split
      · exact measurableSet_lt (measurable_pi_apply _) measurable_const
      · exact MeasurableSet.univ
    · split
      · exact measurableSet_lt measurable_const (measurable_pi_apply _)
      · exact MeasurableSet.univ
  · have he : absoluteCalendarBoundaryCell n τ k=∅ := by
      ext d
      simp [absoluteCalendarBoundaryCell,AbsoluteClockCutBoundary,hk]
    rw [he]
    exact MeasurableSet.empty

/-- Exhausting a finite physical calendar at one cut is an identity
of integrals for every nonnegative measurable test, not only for
probabilities of single count cells. -/
theorem absolute_clock_lintegral_partition (n : ℕ) (β τ : ℝ)
    (F : (Fin n→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ d in strictAbsoluteCalendar n β,F d) =
      ∑ k : Fin (n+1),∫⁻ d in absoluteCalendarBoundaryCell n τ k.val ∩
        strictAbsoluteCalendar n β,F d := by
  let U := strictAbsoluteCalendar n β
  let C (k : Fin (n+1)) := absoluteCalendarBoundaryCell n τ k.val
  have hsum : F =ᵐ[(volume : Measure (Fin n→ℝ)).restrict U]
      (fun d=>∑ k : Fin (n+1),(C k).indicator F d) := by
    filter_upwards [absolute_clock_cut_partition_ae n β τ] with d hd
    obtain ⟨p,hp,huniq⟩ := hd
    let i : Fin (n+1) := ⟨p,Nat.lt_succ_of_le hp.1⟩
    symm
    rw [Finset.sum_eq_single i]
    · exact Set.indicator_of_mem (show d∈C i from hp) F
    · intro j _ hj
      apply Set.indicator_of_notMem
      intro hj'
      exact hj (Fin.ext (huniq j.val hj'))
    · simp only [Finset.mem_univ,not_true_eq_false,IsEmpty.forall_iff]
  rw [lintegral_congr_ae hsum,lintegral_finsetSum Finset.univ
    (fun k _=>hF.indicator (absoluteCalendarBoundaryCell_measurable n τ k.val))]
  apply Finset.sum_congr rfl
  intro k _
  rw [lintegral_indicator (absoluteCalendarBoundaryCell_measurable n τ k.val),
    Measure.restrict_restrict (absoluteCalendarBoundaryCell_measurable n τ k.val)]

private theorem countCell_inter_iff_slice {p q : ℕ} (β τ : ℝ) :
    absoluteCalendarBoundaryCell (p+q) τ p ∩ strictAbsoluteCalendar (p+q) β =
      absoluteCalendarSlice p q β τ := by
  ext d
  change (AbsoluteClockCutBoundary d τ p ∧ d∈strictAbsoluteCalendar (p+q) β) ↔
    (d∈strictAbsoluteCalendar (p+q) β ∧
      (∀ i : Fin p,d (i.castAdd q)<τ) ∧ (∀ i : Fin q,τ<d (i.natAdd p)))
  constructor
  · rintro ⟨⟨_,hL,hR⟩,hS⟩
    exact ⟨hS,fun i=>hL (i.castAdd q) i.isLt,fun i=>hR (i.natAdd p) (Nat.le_add_right _ _)⟩
  · rintro ⟨hS,hL,hR⟩
    refine ⟨⟨Nat.le_add_right _ _,?_,?_⟩,hS⟩
    · intro i hi
      refine Fin.addCases (motive:=fun i=>i.val<p→d i<τ)
        (fun j _=>hL j) (fun j hj=>False.elim ?_) i hi
      have h : p+j.val<p := hj
      omega
    · intro i hi
      refine Fin.addCases (motive:=fun i=>p ≤ i.val→τ<d i)
        (fun j hj=>False.elim (Nat.not_le_of_lt j.isLt hj)) (fun j _=>hR j) i hi

private def countBoundaryEquiv : (ℕ×ℕ) ≃ (Σ n : ℕ,Fin (n+1)) where
  toFun w := ⟨w.1+w.2,⟨w.1,by omega⟩⟩
  invFun w := (w.2.val,w.1-w.2.val)
  left_inv w := by
    ext
    · rfl
    · dsimp
      omega
  right_inv w := by
    have h' : w.2.val+(w.1-w.2.val)=w.1 := by have := w.2.isLt; omega
    exact Sigma.ext h' ((Fin.heq_ext_iff (congrArg (fun n => n+1) h')).mpr rfl)

private theorem physical_clock_mass_factor (Γ β τ : ℝ) (hΓ : 0≤Γ) (p q : ℕ) :
    ENNReal.ofReal (Real.exp (-Γ*β)*Γ^(p+q)) =
      ENNReal.ofReal (Real.exp (-Γ*τ)*Γ^p)*
        ENNReal.ofReal (Real.exp (-Γ*(β-τ))*Γ^q) := by
  rw [←ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΓ _)), pow_add]
  have h : Real.exp (-Γ*β)=Real.exp (-Γ*τ)*Real.exp (-Γ*(β-τ)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [h]
  congr 1
  ring

def normalizedPhysicalClockTest (Γ β : ℝ) (F : ∀ n,(Fin n→ℝ)→ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n,ENNReal.ofReal (Real.exp (-Γ*β)*Γ^n)*
    (∫⁻ d in strictAbsoluteCalendar n β,F n d)

/-- Exact unrestricted count-mixture test across one arbitrary cut.
This is the physical Markov regeneration identity for *arbitrary*
nonnegative measurable tests of the joined ordered clocks, with the
same time law and no Gaussian bath assumptions. -/
theorem normalized_physical_clock_cut (Γ β τ : ℝ) (hΓ : 0≤Γ)
    (hτ : 0≤τ) (hτβ : τ≤β) (F : ∀ n,(Fin n→ℝ)→ℝ≥0∞)
    (hF : ∀ n,Measurable (F n)) :
    normalizedPhysicalClockTest Γ β F =
      ∑' w : ℕ×ℕ,
        (ENNReal.ofReal (Real.exp (-Γ*τ)*Γ^w.1)*
          ENNReal.ofReal (Real.exp (-Γ*(β-τ))*Γ^w.2))*
        (∫⁻ x : (Fin w.1→ℝ)×(Fin w.2→ℝ),F (w.1+w.2) (joinedPhysicalCutClock w.1 w.2 τ x)
          ∂(((volume : Measure (Fin w.1→ℝ)).restrict (strictAbsoluteCalendar w.1 τ)).prod
            ((volume : Measure (Fin w.2→ℝ)).restrict (strictAbsoluteCalendar w.2 (β-τ))))) := by
  let G (n : ℕ) (k : Fin (n+1)) := ENNReal.ofReal (Real.exp (-Γ*β)*Γ^n)*
    (∫⁻ d in absoluteCalendarBoundaryCell n τ k.val∩strictAbsoluteCalendar n β,F n d)
  calc
    _ = ∑' n,∑' k : Fin (n+1),G n k := by
      unfold normalizedPhysicalClockTest
      apply tsum_congr
      intro n
      rw [absolute_clock_lintegral_partition n β τ (F n) (hF n),tsum_fintype,Finset.mul_sum]
    _ = ∑' w : ℕ×ℕ,G (w.1+w.2) ⟨w.1,by omega⟩ := by
      rw [←ENNReal.tsum_sigma]
      exact (countBoundaryEquiv.tsum_eq (fun z=>G z.1 z.2)).symm
    _ = _ := by
      apply tsum_congr
      intro w
      unfold G
      rw [countCell_inter_iff_slice,physical_clock_mass_factor Γ β τ hΓ w.1 w.2]
      congr 1
      have h := (joinedPhysicalCutClock_preserves_restricted w.1 w.2 hτ hτβ)
      exact (h.lintegral_comp (hF _)).symm

#print axioms absolute_clock_lintegral_partition
#print axioms normalized_physical_clock_cut

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalNormalizedClockMeasure


noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

theorem strictAbsoluteCalendar_measure (n : ℕ) {β : ℝ} (hβ : 0≤β) :
    (volume : Measure (Fin n→ℝ)) (strictAbsoluteCalendar n β)=ENNReal.ofReal (β^n/(n.factorial:ℝ)) := by
  have hs : strictAbsoluteCalendar n β ⊆ Icc (fun _=>0) (fun _=>β) :=
    fun _ hd=>strictAbsoluteCalendar_mem_closed_box n hd
  have hf : (volume : Measure (Fin n→ℝ)) (strictAbsoluteCalendar n β)<⊤ :=
    (measure_mono hs).trans_lt isCompact_Icc.measure_lt_top
  rw [←strict_absolute_calendar_factorial n hβ,measureReal_def,ENNReal.ofReal_toReal hf.ne]

/-- Literal normalized real-time jump-clock law of the original
unmarked spin. The initial state is fixed here; a fair spin is a finite
mixture of the two choices, as in the exact source. -/
def originalFixedSpinClockMeasure (Γ β : ℝ) (s : Bool) : Measure Marked.PathP :=
  Measure.sum (fun n => ENNReal.ofReal (Real.exp (-Γ*β)*Γ^n) •
    ((volume : Measure (Fin n→ℝ)).restrict (strictAbsoluteCalendar n β)).map
      (physicalAbsoluteClockPath s))

theorem originalFixedSpinClockMeasure_lintegral (Γ β : ℝ) (s : Bool)
    (F : Marked.PathP→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y,F y ∂originalFixedSpinClockMeasure Γ β s) =
      normalizedPhysicalClockTest Γ β (fun _ d=>F (physicalAbsoluteClockPath s d)) := by
  unfold originalFixedSpinClockMeasure normalizedPhysicalClockTest
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure,lintegral_map hF (physicalAbsoluteClockPath_measurable n s)]
  rfl

private theorem original_clock_exp_factorial_hasSum (u : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-u)*(u^n/(n.factorial:ℝ))) 1 := by
  have h : HasSum (fun n : ℕ => u^n/(n.factorial:ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have hw : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [← hw]
  exact h.mul_left _

private theorem normalized_original_clock_count_mass (Γ β : ℝ) (hΓ : 0≤Γ) (hβ : 0≤β) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-Γ*β)*Γ^n)*
        (volume : Measure (Fin n→ℝ)) (strictAbsoluteCalendar n β) =
      ENNReal.ofReal (Real.exp (-(Γ*β))*((Γ*β)^n/(n.factorial:ℝ))) := by
  rw [strictAbsoluteCalendar_measure n hβ,
    ←ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΓ n)),mul_pow]
  congr 1
  have h : -Γ*β=-(Γ*β) := by ring
  rw [h]
  ring

theorem originalFixedSpinClockMeasure_probability (Γ β : ℝ) (hΓ : 0≤Γ) (hβ : 0≤β) (s : Bool) :
    IsProbabilityMeasure (originalFixedSpinClockMeasure Γ β s) where
  measure_univ := by
    have h := originalFixedSpinClockMeasure_lintegral Γ β s (fun _=>1) measurable_const
    simp only [lintegral_const,one_mul] at h
    rw [h]
    unfold normalizedPhysicalClockTest
    simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]
    simp_rw [normalized_original_clock_count_mass Γ β hΓ hβ]
    rw [←ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hΓ hβ) n) (by positivity)))
      (original_clock_exp_factorial_hasSum (Γ*β)).summable,
      (original_clock_exp_factorial_hasSum (Γ*β)).tsum_eq,ENNReal.ofReal_one]

theorem originalFixedSpinClockMeasure_endpoint (Γ β : ℝ) (hΓ : 0≤Γ) (hβ : 0≤β) (a b : Bool) :
    originalFixedSpinClockMeasure Γ β a {y | Marked.bitP y β=b} =
      ENNReal.ofReal (Marked.poissonP (Γ*β) a b) := by
  let B : Set Marked.PathP := {y | Marked.bitP y β=b}
  have hB : MeasurableSet B := measurableSet_eq_fun (Marked.bitMeas β) measurable_const
  have hI := originalFixedSpinClockMeasure_lintegral Γ β a (B.indicator (fun _=>1))
    (measurable_const.indicator hB)
  rw [lintegral_indicator hB,lintegral_const,one_mul,Measure.restrict_apply_univ] at hI
  change originalFixedSpinClockMeasure Γ β a B=_
  rw [hI]
  unfold normalizedPhysicalClockTest Marked.poissonP
  have hTerm (n : ℕ) :
      (∫⁻ d in strictAbsoluteCalendar n β,(B.indicator (fun _=>1)) (physicalAbsoluteClockPath a d)) =
        if spinAfter a n=b then (volume : Measure (Fin n→ℝ)) (strictAbsoluteCalendar n β) else 0 := by
    have hP (d : Fin n→ℝ) (hd : d∈strictAbsoluteCalendar n β) :
        B.indicator (fun _=>1) (physicalAbsoluteClockPath a d) =
          (if spinAfter a n=b then (1:ℝ≥0∞) else 0) := by
      have h : (physicalAbsoluteClockPath a d)∈B ↔ spinAfter a n=b := by
        change Marked.bitP (physicalAbsoluteClockPath a d) β=b ↔ _
        rw [physicalAbsoluteClockPath_final a d hd]
      by_cases hb : spinAfter a n=b
      · rw [Set.indicator_of_mem (h.mpr hb),if_pos hb]
      · rw [Set.indicator_of_notMem (fun w=>hb (h.mp w)),if_neg hb]
    rw [lintegral_congr_ae ((ae_restrict_mem (strictAbsoluteCalendar_measurable n β)).mono hP),
      lintegral_const,Measure.restrict_apply_univ]
    split_ifs <;> simp
  simp_rw [hTerm,←spinAfter_eq_RateP_nextBit]
  have hnon (n : ℕ) : 0≤(if spinAfter a n=b then Real.exp (-(Γ*β))*((Γ*β)^n/(n.factorial:ℝ)) else 0) := by
    split
    · exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hΓ hβ) _) (by positivity))
    · exact le_rfl
  have hS : Summable (fun n : ℕ => if spinAfter a n=b then
      Real.exp (-(Γ*β))*((Γ*β)^n/(n.factorial:ℝ)) else 0) :=
    Summable.of_nonneg_of_le hnon (fun n=>by
      split
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hΓ hβ) _) (by positivity)))
      (original_clock_exp_factorial_hasSum (Γ*β)).summable
  rw [ENNReal.ofReal_tsum_of_nonneg hnon hS]
  apply tsum_congr
  intro n
  by_cases hn : spinAfter a n=b
  · rw [if_pos hn,if_pos hn,normalized_original_clock_count_mass Γ β hΓ hβ]
  · rw [if_neg hn,if_neg hn,mul_zero,ENNReal.ofReal_zero]

#print axioms originalFixedSpinClockMeasure_lintegral
#print axioms originalFixedSpinClockMeasure_probability
#print axioms originalFixedSpinClockMeasure_endpoint

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalArbitraryCylinderRegeneration


noncomputable section
open Set MeasureTheory Filter Finset
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- An arbitrary finite list of designated spin readings. The order of
the list does not matter for this set; chronological order will only
be needed to match the source formula for its probability. -/
def finitePhysicalClockReadings {n : ℕ} (t : Fin n→ℝ) (b : Fin n→Bool) : Set Marked.PathP :=
  {y | ∀ i,Marked.bitP y (t i)=b i}

theorem finitePhysicalClockReadings_measurable {n : ℕ} (t : Fin n→ℝ) (b : Fin n→Bool) :
    MeasurableSet (finitePhysicalClockReadings t b) := by
  have he : finitePhysicalClockReadings t b =
      ⋂ i : Fin n,{y : Marked.PathP | Marked.bitP y (t i)=b i} := by
    ext y
    simp [finitePhysicalClockReadings]
  rw [he]
  exact MeasurableSet.iInter (fun i=>measurableSet_eq_fun (Marked.bitMeas _) measurable_const)

def physicalClockPinnedAt (τ : ℝ) (b : Bool) : Set Marked.PathP :=
  {y | Marked.bitP y τ=b}

theorem physicalClockPinnedAt_measurable (τ : ℝ) (b : Bool) :
    MeasurableSet (physicalClockPinnedAt τ b) :=
  measurableSet_eq_fun (Marked.bitMeas τ) measurable_const

private def shapePathIndicator (T : Set Marked.PathP) (s : Bool) {n : ℕ}
    (d : Fin n→ℝ) : ℝ≥0∞ :=
  T.indicator (fun _=>1) (physicalAbsoluteClockPath s d)

private theorem shapePathIndicator_measurable {T : Set Marked.PathP} (hT : MeasurableSet T)
    (s : Bool) (n : ℕ) : Measurable (@shapePathIndicator T s n) :=
  (measurable_const.indicator hT).comp (physicalAbsoluteClockPath_measurable n s)

private theorem originalFixedSpinClockMeasure_apply (Γ β : ℝ) (s : Bool)
    {T : Set Marked.PathP} (hT : MeasurableSet T) :
    originalFixedSpinClockMeasure Γ β s T=
      normalizedPhysicalClockTest Γ β (fun _ d=>shapePathIndicator T s d) := by
  have h := originalFixedSpinClockMeasure_lintegral Γ β s (T.indicator (fun _=>1))
    (measurable_const.indicator hT)
  rwa [lintegral_indicator hT,lintegral_const,one_mul,Measure.restrict_apply_univ] at h

/-- Genuine arbitrary finite cylinder regeneration at a deterministic
physical cut. The post-cut prior starts at the actual boundary spin,
and no spin or oscillator tilt is reset. This theorem is only about
the unweighted physical clock law. -/
theorem original_clock_arbitrary_cylinder_regeneration {k l : ℕ} (Γ β τ : ℝ)
    (hΓ : 0≤Γ) (hτ : 0≤τ) (hτβ : τ≤β) (s b : Bool)
    (x : Fin k→ℝ) (xs : Fin k→Bool) (hx : ∀ i,x i≤τ)
    (y : Fin l→ℝ) (ys : Fin l→Bool) (hy : ∀ i,0≤y i) :
    originalFixedSpinClockMeasure Γ β s
        ((finitePhysicalClockReadings x xs∩physicalClockPinnedAt τ b)∩
          finitePhysicalClockReadings (fun j=>τ+y j) ys) =
      originalFixedSpinClockMeasure Γ τ s (finitePhysicalClockReadings x xs∩physicalClockPinnedAt τ b) *
        originalFixedSpinClockMeasure Γ (β-τ) b (finitePhysicalClockReadings y ys) := by
  let L := finitePhysicalClockReadings x xs∩physicalClockPinnedAt τ b
  let R := finitePhysicalClockReadings y ys
  let S := L∩finitePhysicalClockReadings (fun j=>τ+y j) ys
  have hL : MeasurableSet L := (finitePhysicalClockReadings_measurable x xs).inter
    (physicalClockPinnedAt_measurable τ b)
  have hR : MeasurableSet R := finitePhysicalClockReadings_measurable y ys
  have hS : MeasurableSet S := hL.inter (finitePhysicalClockReadings_measurable _ _)
  change originalFixedSpinClockMeasure Γ β s S =
    originalFixedSpinClockMeasure Γ τ s L*originalFixedSpinClockMeasure Γ (β-τ) b R
  rw [originalFixedSpinClockMeasure_apply Γ β s hS,
    originalFixedSpinClockMeasure_apply Γ τ s hL,
    originalFixedSpinClockMeasure_apply Γ (β-τ) b hR,
    normalized_physical_clock_cut Γ β τ hΓ hτ hτβ _ (shapePathIndicator_measurable hS s)]
  let A (p : ℕ) := ((volume : Measure (Fin p→ℝ)).restrict (strictAbsoluteCalendar p τ))
  let B (q : ℕ) := ((volume : Measure (Fin q→ℝ)).restrict (strictAbsoluteCalendar q (β-τ)))
  let AL (p : ℕ) := ENNReal.ofReal (Real.exp (-Γ*τ)*Γ^p)
  let BR (q : ℕ) := ENNReal.ofReal (Real.exp (-Γ*(β-τ))*Γ^q)
  let I (p : ℕ) := ∫⁻ d,shapePathIndicator L s d ∂A p
  let J (q : ℕ) := ∫⁻ d,shapePathIndicator R b d ∂B q
  have hj (p q : ℕ) :
      (∫⁻ w : (Fin p→ℝ)×(Fin q→ℝ),
        shapePathIndicator S s (joinedPhysicalCutClock p q τ w) ∂(A p).prod (B q)) =
          I p * J q := by
    have hMeas : MeasurableSet (strictAbsoluteCalendar p τ ×ˢ strictAbsoluteCalendar q (β-τ)) :=
      (strictAbsoluteCalendar_measurable p τ).prod (strictAbsoluteCalendar_measurable q (β-τ))
    have hAE : ∀ᵐ w ∂(A p).prod (B q),
        w.1∈strictAbsoluteCalendar p τ ∧ w.2∈strictAbsoluteCalendar q (β-τ) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem hMeas).mpr (by
        filter_upwards [ae_restrict_mem (strictAbsoluteCalendar_measurable p τ)] with a ha
        filter_upwards [ae_restrict_mem (strictAbsoluteCalendar_measurable q (β-τ))] with c hc
        exact ⟨ha,hc⟩)
    have hEq : (fun w : (Fin p→ℝ)×(Fin q→ℝ) =>
        shapePathIndicator S s (joinedPhysicalCutClock p q τ w)) =ᵐ[(A p).prod (B q)]
          (fun w=>shapePathIndicator L s w.1*shapePathIndicator R b w.2) := by
      filter_upwards [hAE] with w hw
      have hbefore : ∀ i, w.1 i<τ :=
        fun i=>(((strictAbsoluteCalendar_iff p τ w.1).mp hw.1).1 i).2
      have hafter : ∀ i,0<w.2 i :=
        fun i=>(((strictAbsoluteCalendar_iff q (β-τ) w.2).mp hw.2).1 i).1
      let f := physicalAbsoluteClockPath s (joinedPhysicalCutClock p q τ w)
      let left := physicalAbsoluteClockPath s w.1
      let right := physicalAbsoluteClockPath b w.2
      have hf (t : ℝ) (ht : t≤τ) :
          Marked.bitP f t=Marked.bitP left t :=
        physicalClockSpinAt_join_before ht w hafter s
      have hLmem : f∈L ↔ left∈L := by
        constructor
        · rintro ⟨hfread,hfp⟩
          exact ⟨fun i=>(hf (x i) (hx i)).symm.trans (hfread i),(hf τ le_rfl).symm.trans hfp⟩
        · rintro ⟨hlread,hlp⟩
          exact ⟨fun i=>(hf (x i) (hx i)).trans (hlread i),(hf τ le_rfl).trans hlp⟩
      have hRmem (hl : left∈L) :
          f∈finitePhysicalClockReadings (fun j=>τ+y j) ys ↔ right∈R := by
        have hpin : Marked.bitP left τ=b := hl.2
        rw [show Marked.bitP left τ=spinAfter s p from physicalAbsoluteClockPath_final s w.1 hw.1] at hpin
        have hval (j : Fin l) : Marked.bitP f (τ+y j)=Marked.bitP right (y j) := by
          change physicalClockSpinAt s (joinedPhysicalCutClock p q τ w) (τ+y j)=
            physicalClockSpinAt b w.2 (y j)
          rw [physicalClockSpinAt_join_after (le_add_of_nonneg_right (hy j)) w hbefore s,
            hpin,add_sub_cancel_left]
        constructor
        · intro hr j
          exact (hval j).symm.trans (hr j)
        · intro hr j
          exact (hval j).trans (hr j)
      have hSmem : f∈S ↔ left∈L ∧ right∈R := by
        constructor
        · intro h
          have hl := hLmem.mp h.1
          exact ⟨hl,(hRmem hl).mp h.2⟩
        · rintro ⟨hl,hr⟩
          exact ⟨hLmem.mpr hl,(hRmem hl).mpr hr⟩
      change S.indicator (fun _=>1) f=L.indicator (fun _=>1) left*R.indicator (fun _=>1) right
      by_cases hl : left∈L <;> by_cases hr : right∈R
      · simp [hl,hr,hSmem.mpr ⟨hl,hr⟩]
      · have hnot : f∉S := fun hf=>hr (hSmem.mp hf).2
        simp [hl,hr,hnot]
      · have hnot : f∉S := fun hf=>hl (hSmem.mp hf).1
        simp [hl,hr,hnot]
      · have hnot : f∉S := fun hf=>hl (hSmem.mp hf).1
        simp [hl,hr,hnot]
    rw [lintegral_congr_ae hEq,lintegral_prod_mul
      (shapePathIndicator_measurable hL s p).aemeasurable
      (shapePathIndicator_measurable hR b q).aemeasurable]
  change (∑' w : ℕ×ℕ,(AL w.1*BR w.2)*
    (∫⁻ d,shapePathIndicator S s (joinedPhysicalCutClock w.1 w.2 τ d) ∂(A w.1).prod (B w.2))) =
      (∑' p,AL p*I p)*(∑' q,BR q*J q)
  simp_rw [hj]
  rw [ENNReal.tsum_prod' (f:=fun w : ℕ×ℕ => AL w.1*BR w.2*(I w.1*J w.2))]
  calc
    _ = ∑' p,∑' q,(AL p*I p)*(BR q*J q) := by
      apply tsum_congr
      intro p
      apply tsum_congr
      intro q
      ac_rfl
    _ = _ := by
      simp_rw [ENNReal.tsum_mul_left]
      exact ENNReal.tsum_mul_right

#print axioms original_clock_arbitrary_cylinder_regeneration

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalFiniteClockCylinderFormula


noncomputable section
open Set MeasureTheory Filter Finset
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

theorem originalFixedSpinClock_initial_ae (Γ β : ℝ) (s : Bool) :
    ∀ᵐ y ∂originalFixedSpinClockMeasure Γ β s,Marked.bitP y 0=s := by
  rw [ae_iff]
  let T : Set Marked.PathP := (physicalClockPinnedAt 0 s)ᶜ
  have hT : MeasurableSet T := (physicalClockPinnedAt_measurable 0 s).compl
  have h := originalFixedSpinClockMeasure_lintegral Γ β s
    (T.indicator (fun _=>1)) (measurable_const.indicator hT)
  rw [lintegral_indicator hT,lintegral_const,one_mul,Measure.restrict_apply_univ] at h
  change originalFixedSpinClockMeasure Γ β s T=0
  rw [h]
  unfold normalizedPhysicalClockTest
  have h0 (n : ℕ) :
      (∫⁻ d in strictAbsoluteCalendar n β,(T.indicator (fun _=>1)) (physicalAbsoluteClockPath s d))=0 := by
    rw [lintegral_congr_ae (g:=fun _=>0) ?_,lintegral_zero]
    filter_upwards [ae_restrict_mem (strictAbsoluteCalendar_measurable n β)] with d hd
    have hn : physicalAbsoluteClockPath s d∉T := by
      change ¬(Marked.bitP (physicalAbsoluteClockPath s d) 0≠s)
      exact not_not_intro (physicalAbsoluteClockPath_initial s d hd)
    exact Set.indicator_of_notMem hn _
  simp_rw [h0,mul_zero,tsum_zero]

/-- All finite nonuniform physical readings, from the initial reading at
time zero through the final reading at the exact β endpoint, factor
into precisely the original source Poisson parity transitions. -/
theorem original_fixed_spin_all_finite_cylinders (Γ : ℝ) (hΓ : 0≤Γ)
    (n : ℕ) {β : ℝ} (hβ : 0≤β) (x : Fin (n+1)→ℝ) (z : Fin (n+1)→Bool)
    (hx : StrictMono x) (h₀ : x 0=0) (hβx : x (Fin.last n)=β) (s : Bool) :
    originalFixedSpinClockMeasure Γ β s (finitePhysicalClockReadings x z) =
      if s=z 0 then
        ∏ i : Fin n, ENNReal.ofReal (Marked.poissonP (Γ*(x i.succ-x i.castSucc)) (z i.castSucc) (z i.succ))
      else 0 := by
  induction n generalizing β with
  | zero =>
    have hE : finitePhysicalClockReadings x z=physicalClockPinnedAt 0 (z 0) := by
      ext v
      constructor
      · intro h
        change Marked.bitP v 0=z 0
        rw [←h₀]
        exact h 0
      · intro h i
        have hi : i=0 := by
          apply Fin.ext
          have := i.isLt
          omega
        subst i
        change Marked.bitP v (x 0)=z 0
        rw [h₀]
        exact h
    rw [hE]
    let μ := originalFixedSpinClockMeasure Γ β s
    have hI := originalFixedSpinClock_initial_ae Γ β s
    by_cases hs : s=z 0
    · rw [if_pos hs]
      have he : physicalClockPinnedAt 0 (z 0) =ᵐ[μ] (univ : Set Marked.PathP) := by
        filter_upwards [hI] with y hy
        change (Marked.bitP y 0=z 0) = True
        exact propext (iff_of_true (hy.trans hs) trivial)
      have hν := originalFixedSpinClockMeasure_probability Γ β hΓ hβ s
      rw [measure_congr he,hν.measure_univ]
      simp
    · rw [if_neg hs]
      have he : physicalClockPinnedAt 0 (z 0) =ᵐ[μ] (∅ : Set Marked.PathP) := by
        filter_upwards [hI] with y hy
        change (Marked.bitP y 0=z 0) = False
        exact propext (iff_false_intro (fun h=>hs (hy.symm.trans h)))
      rw [measure_congr he,measure_empty]
  | succ n hn =>
    let τ := x (Fin.last n).castSucc
    let b := z (Fin.last n).castSucc
    let xp (i : Fin (n+1)) := x i.castSucc
    let zp (i : Fin (n+1)) := z i.castSucc
    let yr (_ : Fin 1) := β-τ
    let zr (_ : Fin 1) := z (Fin.last (n+1))
    have hτ : 0≤τ := by rw [←h₀]; exact hx.monotone (Fin.zero_le _)
    have hτβ : τ≤β := by rw [←hβx]; exact (hx (Fin.castSucc_lt_last _)).le
    have hxp : StrictMono xp := fun _ _ h=>hx (Fin.castSucc_lt_castSucc_iff.mpr h)
    have hxp₀ : xp 0=0 := h₀
    have hxpτ : xp (Fin.last n)=τ := rfl
    have hL (i : Fin (n+1)) : xp i≤τ := hx.monotone
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
    have hR (i : Fin 1) : 0≤yr i := sub_nonneg.mpr hτβ
    have hC : finitePhysicalClockReadings x z=
        ((finitePhysicalClockReadings xp zp∩physicalClockPinnedAt τ b)∩
          finitePhysicalClockReadings (fun i=>τ+yr i) zr) := by
      ext v
      constructor
      · intro h
        refine ⟨⟨fun i=>h i.castSucc,h (Fin.last n).castSucc⟩,fun _=>?_⟩
        change Marked.bitP v (τ+(β-τ))=z (Fin.last (n+1))
        rw [show τ+(β-τ)=β by ring,←hβx]
        exact h _
      · rintro ⟨⟨hl,_⟩,hr⟩ i
        refine Fin.lastCases (motive:=fun i=>Marked.bitP v (x i)=z i) ?_ (fun j=>hl j) i
        have h := hr 0
        change Marked.bitP v (τ+(β-τ))=z (Fin.last (n+1)) at h
        rwa [show τ+(β-τ)=β by ring,←hβx] at h
    have hLpin : finitePhysicalClockReadings xp zp∩physicalClockPinnedAt τ b =
        finitePhysicalClockReadings xp zp := by
      apply Set.inter_eq_left.mpr
      intro v hv
      exact hv (Fin.last n)
    have hRpin : finitePhysicalClockReadings yr zr=physicalClockPinnedAt (β-τ) (z (Fin.last (n+1))) := by
      ext v
      exact ⟨fun h=>h 0,fun h _=>h⟩
    rw [hC,original_clock_arbitrary_cylinder_regeneration Γ β τ hΓ hτ hτβ s b xp zp hL yr zr hR,
      hLpin,hRpin,physicalClockPinnedAt,originalFixedSpinClockMeasure_endpoint Γ (β-τ) hΓ (sub_nonneg.mpr hτβ),
      hn hτ xp zp hxp hxp₀ hxpτ]
    by_cases hs : s=z 0
    · have hs' : s=zp 0 := hs
      rw [if_pos hs,if_pos hs',Fin.prod_univ_castSucc]
      congr 1
      unfold τ b
      rw [←hβx,Fin.succ_last]
    · have hs' : s≠zp 0 := hs
      rw [if_neg hs,if_neg hs',zero_mul]

#print axioms originalFixedSpinClock_initial_ae
#print axioms original_fixed_spin_all_finite_cylinders

end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalFairClockMatchesRateP


noncomputable section
open Set MeasureTheory Filter Finset
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- The true original physical clock with its two equal initial spin
weights. This is derived from the ordered Hamiltonian clocks, rather
than postulating the Markov prior. -/
def originalFairClockMeasure (Γ β : ℝ) : Measure Marked.PathP :=
  (2:ℝ≥0∞)⁻¹ • (originalFixedSpinClockMeasure Γ β false+originalFixedSpinClockMeasure Γ β true)

private theorem poissonWeight_nonnegative {u : ℝ} (hu : 0≤u) (a b : Bool) : 0≤Marked.poissonP u a b := by
  unfold Marked.poissonP
  apply tsum_nonneg
  intro n
  split
  · exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg hu _) (by positivity))
  · exact le_rfl

/-- Exact equality of all finite physical readout cylinders with the
manuscript's independent RateP specification. The canonical clock may
begin at any translated origin, so long as its real durations match
the actual operator's elapsed clock, with both endpoints included. -/
theorem original_fair_clock_all_cylinders_match_RateP {μ : Measure Marked.PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : Marked.RateP Γ μ) (hΓ : 0≤Γ) (n : ℕ) {β : ℝ} (hβ : 0≤β)
    (x : Fin (n+1)→ℝ) (z : Fin (n+1)→Bool) (hx : StrictMono x)
    (h₀ : x 0=0) (hβx : x (Fin.last n)=β) (origin : ℝ) :
    originalFairClockMeasure Γ β (finitePhysicalClockReadings x z)=
      μ (Marked.cylP (fun i=>origin+x i) z) := by
  let xp (i : Fin (n+1)) := origin+x i
  have hxp : StrictMono xp := by
    intro i j hij
    change origin+x i<origin+x j
    linarith only [hx hij]
  let W (i : Fin n) := Marked.poissonP (Γ*(x i.succ-x i.castSucc)) (z i.castSucc) (z i.succ)
  have hW (i : Fin n) : 0≤W i :=
    poissonWeight_nonnegative (mul_nonneg hΓ (sub_nonneg.mpr (hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le)) _ _
  have hreal := Marked.priorRestriction prior xp hxp z
  have hM : μ (Marked.cylP xp z)=ENNReal.ofReal ((1/2)*Marked.piecesP Γ xp z) := by
    rw [←hreal,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have ht (i : Fin n) : xp i.succ-xp i.castSucc=x i.succ-x i.castSucc := by unfold xp; ring
  have hC : Marked.piecesP Γ xp z=∏ i,W i := by
    unfold Marked.piecesP
    simp_rw [ht,←Marked.poissonTransition]
    rfl
  change originalFairClockMeasure Γ β (finitePhysicalClockReadings x z)=μ (Marked.cylP xp z)
  rw [hM,hC,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
    ENNReal.ofReal_prod_of_nonneg (fun i _=>hW i)]
  have hHalf : ENNReal.ofReal (1/2)=(2:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [originalFairClockMeasure,Measure.smul_apply,Measure.add_apply,hHalf,
    original_fixed_spin_all_finite_cylinders Γ hΓ n hβ x z hx h₀ hβx false,
    original_fixed_spin_all_finite_cylinders Γ hΓ n hβ x z hx h₀ hβx true]
  change (2:ℝ≥0∞)⁻¹*((if false=z 0 then ∏ i,ENNReal.ofReal (W i) else 0)+
    (if true=z 0 then ∏ i,ENNReal.ofReal (W i) else 0))=_
  cases z 0 <;> simp

private theorem finite_clock_test_lintegral (μ : Measure Marked.PathP) (n : ℕ)
    (x : Fin (n+1)→ℝ) (F : (Fin (n+1)→Bool)→ℝ≥0∞) :
    (∫⁻ y,F (Marked.sampleP x y) ∂μ) = ∑ z : Fin (n+1)→Bool,F z*μ (Marked.cylP x z) := by
  let A (z : Fin (n+1)→Bool) := Marked.cylP x z
  have h (y : Marked.PathP) :
      F (Marked.sampleP x y)=∑ z : Fin (n+1)→Bool,(A z).indicator (fun _=>F z) y := by
    symm
    rw [Finset.sum_eq_single (Marked.sampleP x y)]
    · exact Set.indicator_of_mem rfl _
    · intro z _ hz
      exact Set.indicator_of_notMem (fun h=>hz h.symm) _
    · simp
  simp_rw [h]
  rw [lintegral_finsetSum Finset.univ (fun z _=>measurable_const.indicator (Marked.cylinderMeas x z))]
  apply Finset.sum_congr rfl
  intro z _
  rw [lintegral_indicator (Marked.cylinderMeas x z),lintegral_const,Measure.restrict_apply_univ]

/-- Every nonnegative bounded or measurable finite sample test of the
physical clock has exactly the original RateP expectation, not just
an asymptotic or univariate correlation. In particular a finite bath
quadrature, parity closure and any retained spin readouts are legal
simultaneous sample tests here. -/
theorem original_fair_clock_all_sample_tests_match_RateP {μ : Measure Marked.PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : Marked.RateP Γ μ) (hΓ : 0≤Γ) (n : ℕ) {β : ℝ} (hβ : 0≤β)
    (x : Fin (n+1)→ℝ) (hx : StrictMono x) (h₀ : x 0=0) (hβx : x (Fin.last n)=β)
    (origin : ℝ) (F : (Fin (n+1)→Bool)→ℝ≥0∞) :
    (∫⁻ y,F (Marked.sampleP x y) ∂originalFairClockMeasure Γ β) =
      ∫⁻ y,F (Marked.sampleP (fun i=>origin+x i) y) ∂μ := by
  rw [finite_clock_test_lintegral,finite_clock_test_lintegral]
  apply Finset.sum_congr rfl
  intro z _
  have he : Marked.cylP x z=finitePhysicalClockReadings x z := by
    ext y
    exact ⟨fun h i=>congrFun h i,fun h=>funext h⟩
  rw [he,original_fair_clock_all_cylinders_match_RateP prior hΓ n hβ x z hx h₀ hβx origin]

#print axioms original_fair_clock_all_cylinders_match_RateP
#print axioms original_fair_clock_all_sample_tests_match_RateP

end SK.PhysicalRenewal.Mehl
