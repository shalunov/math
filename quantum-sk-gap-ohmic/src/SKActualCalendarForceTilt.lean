module

public import SKActualRootedCalendar

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory

namespace SK.PhysicalRenewal.Mehl
variable {m : ℕ}

def actualCalendarEdgeLoad (Ω : ℝ) (t f : Fin (m+1)→ℝ) (i : Fin (m+1)) : ℝ :=
  f i*halfRatio (Ω*t i)/Ω

def actualCalendarEndpointLoad (Ω : ℝ) (t f : Fin (m+1)→ℝ) (i : Fin (m+1)) : ℝ :=
  actualCalendarEdgeLoad Ω t f i +
    actualCalendarEdgeLoad Ω t f ((finRotate (m+1)).symm i)

theorem actual_calendar_endpoint_load (Ω : ℝ) (t f : Fin (m+1)→ℝ) (v : Fin (m+1)→ℝ) :
    calendarEndpointSource Ω t f (finRotate (m+1)) v =
      ∑ i, actualCalendarEndpointLoad Ω t f i*v i := by
  let e := finRotate (m+1)
  let a := actualCalendarEdgeLoad Ω t f
  have he : (∑ i,a i*v (e i))=∑ i,a (e.symm i)*v i := by
    apply Finset.sum_equiv e (by simp)
    intro i _
    rw [Equiv.symm_apply_apply]
  unfold calendarEndpointSource integratedBridgeMean
  have hs (i : Fin (m+1)) : f i*((v i+v (e i))*halfRatio (Ω*t i)/Ω) =
      a i*v i+a i*v (e i) := by
    unfold a actualCalendarEdgeLoad
    ring
  change (∑ i,f i*((v i+v (e i))*halfRatio (Ω*t i)/Ω)) = _
  simp_rw [hs,Finset.sum_add_distrib,he]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold actualCalendarEndpointLoad a e
  ring

/-- Exact displacement of every actual endpoint from the physical linear
force, computed by the true rooted periodic Mehler covariance. -/
def actualCalendarForceShift (Ω : ℝ) (t f : Fin (m+1)→ℝ) (j : Fin (m+1)) : ℝ :=
  ∑ i,actualCalendarEndpointLoad Ω t f i*
    loopGreen Ω (∑ k,t k) (actualRootedTime t i j)

theorem actual_calendar_force_shift_precision {Ω : ℝ} (hΩ : 0<Ω) (t f : Fin (m+1)→ℝ)
    (ht : ∀i,0<t i) (v : Fin (m+1)→ℝ) :
    calendarPrecision Ω t (finRotate (m+1)) (actualCalendarForceShift Ω t f) v =
      calendarEndpointSource Ω t f (finRotate (m+1)) v := by
  let e := finRotate (m+1)
  let a := actualCalendarEndpointLoad Ω t f
  let g (i : Fin (m+1)) (j : Fin (m+1)) :=
    loopGreen Ω (∑ k,t k) (actualRootedTime t i j)
  have hZ : actualCalendarForceShift Ω t f = ∑ i, a i • g i := by
    funext j
    rw [Finset.sum_apply]
    rfl
  rw [hZ,actual_calendar_endpoint_load]
  let A := calendarPrecision Ω t e
  change A (∑ i,a i • g i) v = ∑ i,a i*v i
  rw [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  congr 1
  exact actual_calendar_green_inverse hΩ t ht i v

/-- The exact finite physical driven circle, tested against any signed
observable of the actual endpoints, is the unforced physical calendar
translated by the actual periodic Green row. The positive total source
factor is exactly the pinned variance and half the endpoint precision
quadratic. All cut points are the original cumulative clock. -/
theorem actual_calendar_force_tilt {Ω : ℝ} (hΩ : 0<Ω) (t f : Fin (m+1)→ℝ)
    (ht : ∀i,0<t i) (F : (Fin (m+1)→ℝ)→ℝ) :
    let z := actualCalendarForceShift Ω t f
    let e := finRotate (m+1)
    (∫ x,F x*∏ j,drivenKernel Ω (t j) (f j) (x j) (x (e j))) =
      Real.exp (calendarPinnedVariance Ω t f+
        (∑ i,actualCalendarEndpointLoad Ω t f i*z i)/2)*
        ∫ x,F (x+z)*∏ j,kernel Ω (t j) (x j) (x (e j)) := by
  let z := actualCalendarForceShift Ω t f
  let e := finRotate (m+1)
  have ha := actual_calendar_force_shift_precision hΩ t f ht z
  have h := physical_cycle_signed_tilt hΩ t f ht e z
    (actual_calendar_force_shift_precision hΩ t f ht) F
  rw [ha,actual_calendar_endpoint_load] at h
  exact h

#print axioms actual_calendar_force_shift_precision
#print axioms actual_calendar_force_tilt
end SK.PhysicalRenewal.Mehl
