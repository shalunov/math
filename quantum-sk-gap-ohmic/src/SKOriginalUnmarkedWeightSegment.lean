module

public import SKOriginalExactCircleMatching

@[expose] public section


noncomputable section
open Set MeasureTheory Finset
open scoped BigOperators

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

private theorem spinDiagonalKernel_counted_trace {Ω : J→ℝ} (hΩ : ∀l,0<Ω l)
    (g : J→ℝ) {t : ℝ} (ht : 0<t) :
    (∫ x,spinDiagonalKernel Ω g t x x ∂spinPhysicalVolume J) =
      ∑ s : Bool,∫ x,finiteDrivenKernel Ω (physicalSpinForce Ω g s) t x x := by
  have hdiag (x : Bool×(J→ℝ)) :
      spinDiagonalKernel Ω g t x x=finiteDrivenKernel Ω (physicalSpinForce Ω g x.1) t x.2 x.2 := by
    change (if x.1=x.1 then (1:ℝ) else 0)*
      finiteDrivenKernel Ω (physicalSpinForce Ω g x.1) t x.2 x.2=_
    simp
  have hI (s : Bool) : Integrable (fun x : J→ℝ =>
      finiteDrivenKernel Ω (physicalSpinForce Ω g s) t x x) := by
    apply Integrable.of_integral_ne_zero
    rw [finiteDrivenKernel_trace hΩ ht]
    apply (Finset.prod_pos ?_).ne'
    intro l _
    have hs := Real.sinh_pos_iff.mpr (show 0<Ω l*t/2 by have := hΩ l; positivity)
    positivity
  have hMeas : Measurable (fun x : Bool×(J→ℝ) =>
      finiteDrivenKernel Ω (physicalSpinForce Ω g x.1) t x.2 x.2) := by
    apply measurable_from_prod_countable_right
    intro s
    have hC : Continuous (fun x : J→ℝ =>
        finiteDrivenKernel Ω (physicalSpinForce Ω g s) t x x) := by
      unfold finiteDrivenKernel
      apply continuous_finsetProd
      intro j _
      unfold drivenKernel kernel exponent
      fun_prop
    exact hC.measurable
  have hM : AEStronglyMeasurable (fun x => spinDiagonalKernel Ω g t x x) (spinPhysicalVolume J) := by
    simpa only [hdiag] using hMeas.aestronglyMeasurable
  have hJ : Integrable (fun x => spinDiagonalKernel Ω g t x x) (spinPhysicalVolume J) := by
    unfold spinPhysicalVolume
    rw [integrable_prod_iff hM]
    refine ⟨Measure.ae_count_iff.mpr ?_,?_⟩
    · intro s
      simp_rw [hdiag]
      exact hI s
    · exact Integrable.of_finite
  unfold spinPhysicalVolume
  change Integrable (fun x => spinDiagonalKernel Ω g t x x)
    ((Measure.count : Measure Bool).prod volume) at hJ
  rw [integral_prod _ hJ,integral_count]
  simp_rw [hdiag]

private theorem positiveClock_nat_sum {n : ℕ} (d : ℕ→{t : ℝ // 0<t}) :
    (∑ i : Fin (n+1),(d i:ℝ))=orderedClockSum (fun i=>d i) n := by
  rw [Finset.sum_fin_eq_sum_range]
  unfold orderedClockSum
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

/-- Unmarked companion of the exact two-spin folded weight: even
closed original spin words have the very same winding action and
normalizer. The zero-flip spin multiplicity comes from the real
counting trace, not an inserted parity convention. -/
theorem original_closedGap_coefficient_common_ring {Ω : J→ℝ} (hΩ : ∀l,0<Ω l)
    (Γ : ℝ) (g : J→ℝ) (n : ℕ) (d : Fin (n+1)→ℝ) (hd : ∀i,0<d i) :
    let ds := extendPositiveClock d hd
    let β := orderedClockSum (fun i=>ds i) n
    let dt (i : Fin (n+1)) := (ds i:ℝ)
    let K := SKCold.Winding.periodizedBath β (originalBareTime Ω g)
    closedPhysicalGapCoefficient hΩ Γ g n d =
      if Even n then
        (Γ^n*originalCommonRingNormalizer Ω β)*
          ∑ s : Bool, Real.exp (commonPhysicalSpinCalendarAction K dt (fun i=>spinAfter s i))
      else 0 := by
  intro ds β dt K
  let a := physicalCalendarRate hΩ ds n
  have ha := physicalCalendarRate_pos hΩ ds n
  have hcut := physicalCalendarRate_bound hΩ ds n
  have hdt (i : Fin (n+1)) : 0<dt i := (ds i).property
  have hb : (∑ i,dt i)=β := positiveClock_nat_sum ds
  have hA (s : Bool) :
      physicalModesCalendarAction Ω g dt (fun i=>spinAfter s i) =
        commonPhysicalSpinCalendarAction K dt (fun i=>spinAfter s i) := by
    have h := physical_modes_action_is_common_ring hΩ g dt hdt (fun i=>spinAfter s i)
    dsimp only at h
    rw [hb] at h
    exact h
  have hI (s : Bool) :
      (∫ x,(physicalCalendarKernel hΩ g s ds a ha n hcut).value x x) =
        Real.exp (commonPhysicalSpinCalendarAction K dt (fun i=>spinAfter s i))*freeSpatialOscillatorFactor Ω β := by
    rw [actual_physical_closed_calendar_influence hΩ g s ds a ha n hcut]
    change Real.exp (physicalModesCalendarAction Ω g dt (fun i=>spinAfter s i))*
      freeSpatialOscillatorFactor Ω β=_
    rw [hA]
  cases n with
  | zero =>
    have hd0 : (ds 0:ℝ)=d 0 := extendPositiveClock_apply d hd (0:Fin 1)
    have hb0 : β=d 0 := by
      unfold β orderedClockSum
      change (∑ i∈range 1,(ds i:ℝ))=d 0
      simpa using hd0
    have h0 (s : Bool) :
        (∫ x,finiteDrivenKernel Ω (physicalSpinForce Ω g s) (d 0) x x) =
          Real.exp (commonPhysicalSpinCalendarAction K dt (fun i=>spinAfter s i))*
            freeSpatialOscillatorFactor Ω β := by
      rw [←hd0]
      exact hI s
    rw [closedPhysicalGapCoefficient,spinDiagonalKernel_counted_trace hΩ g (hd 0),
      if_pos (show Even 0 from ⟨0,rfl⟩),pow_zero,one_mul,originalCommonRingNormalizer]
    simp_rw [h0]
    rw [←hb0]
    simp_rw [←Finset.sum_mul]
    ring
  | succ n =>
    by_cases hn : Even (n+1)
    · have hPair (s : Bool) :
          (∫ x,∫ y,finiteDrivenKernel Ω (physicalSpinForce Ω g (spinAfter s (n+1)))
            (ds (n+1)) y x*(physicalCalendarKernel hΩ g s ds a ha n
              (fun j i hi=>hcut j i (hi.trans (Nat.le_succ n)))).value x y) =
            Real.exp (commonPhysicalSpinCalendarAction K dt (fun i=>spinAfter s i))*
              freeSpatialOscillatorFactor Ω β := by
        let R := finiteDrivenBoundedPhysical hΩ (ds (n+1)).property
          (physicalSpinForce Ω g (spinAfter s (n+1))) a (fun l=>hcut l (n+1) le_rfl)
        let L := physicalCalendarKernel hΩ g s ds a ha n
          (fun l i hi=>hcut l i (hi.trans (Nat.le_succ n)))
        have h := BoundedPhysicalKernel.physical_closed_pair_eq_composed_diagonal
          (gaussianCalendarWeight_nonneg a) (gaussianCalendarWeight_meas a)
          (gaussianCalendarWeight_memLp a ha) R L
        exact h.trans (hI s)
      rw [closedPhysicalGapCoefficient,dif_pos hd,if_pos hn,if_pos hn]
      change (Γ^(n+1)*Real.exp (β*zeroPoint Ω))*
        (∑ s : Bool,∫ x,∫ y,finiteDrivenKernel Ω (physicalSpinForce Ω g (spinAfter s (n+1)))
          (ds (n+1)) y x*(physicalCalendarKernel hΩ g s ds a ha n
            (fun j i hi=>hcut j i (hi.trans (Nat.le_succ n)))).value x y)=_
      simp_rw [hPair,←Finset.sum_mul]
      unfold originalCommonRingNormalizer
      ring
    · rw [closedPhysicalGapCoefficient,dif_pos hd,if_neg hn,if_neg hn]

#print axioms original_closedGap_coefficient_common_ring

end SK.PhysicalRenewal.Mehl
