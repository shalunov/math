module

public import SKFockCollectiveCalendarGaussian
public import SKFockMehlerFoldedMatch
public import SKFockCalendarProductDensity

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Finset MeasureTheory
open scoped NNReal ENNReal

variable {m : ℕ} {J : Type*} [Fintype J]

def actualCalendarForceCoefficient (Ω g : J→ℝ) (j : J) : ℝ :=
  g j*Real.sqrt (2*Ω j)

def actualSignedCalendarDrive (Ω g : J→ℝ) (sign : Fin (m+1)→ℝ)
    (j : J) (i : Fin (m+1)) : ℝ := -sign i*actualCalendarForceCoefficient Ω g j

def actualCalendarResponseField (Ω g : J→ℝ) (d : Fin (m+1)→ℝ)
    (sign : Fin (m+1)→ℝ) (r : Fin (m+1)) : ℝ :=
  ∑ i,sign i*(∑ j,(actualCalendarForceCoefficient Ω g j)^2*
    actualEndpointContinuousCovariance (Ω j) d i r)

theorem actual_calendar_collective_mean_exact {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (g : J→ℝ) (d : Fin (m+1)→ℝ) (hd : ∀ i,0<d i)
    (sign : Fin (m+1)→ℝ) (r : Fin (m+1)) :
    physicalCalendarCollectiveMean Ω d (actualSignedCalendarDrive Ω g sign)
      (actualCalendarForceCoefficient Ω g) r =
        -actualCalendarResponseField Ω g d sign r := by
  unfold physicalCalendarCollectiveMean actualCalendarResponseField
  simp_rw [actual_endpoint_shift_from_continuous_force (hΩ _) d _ hd r,Finset.mul_sum]
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold actualSignedCalendarDrive
  ring

theorem actual_calendar_collective_variance_exact {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (g : J→ℝ) (d : Fin (m+1)→ℝ) (hd : ∀ i,0<d i) :
    physicalCalendarCollectiveVariance Ω d (actualCalendarForceCoefficient Ω g) =
      ∑ j,(g j)^2*SKFock.periodicOsc (Ω j) (∑ i,d i) 0 := by
  have hb : 0 < ∑ i,d i := Finset.sum_pos (fun i _=>hd i) Finset.univ_nonempty
  unfold physicalCalendarCollectiveVariance actualCalendarForceCoefficient
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (hΩ j).le),
    mul_comm ((g j)^2)]
  exact SKFock.actual_mehler_folded_on_clock (hΩ j) hb 0 (g j) ⟨le_rfl,hb.le⟩

/-- Literal original calendar conditional cubic, with the physical bath
normalization and the actual signed stepwise force. This is not by itself
a statement identifying a trace of the unbounded operator. -/
theorem actual_calendar_physical_force_cubic {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (g : J→ℝ) (d : Fin (m+1)→ℝ) (hd : ∀ i,0<d i)
    (sign : Fin (m+1)→ℝ) (r : Fin (m+1)) :
    let P := volume.withDensity (fun x : J→Fin (m+1)→ℝ => ENNReal.ofReal
      (∏ j,actualNormalizedCalendarWeight (Ω j) d (actualSignedCalendarDrive Ω g sign j) (x j)))
    let F := actualCalendarResponseField Ω g d sign r
    let v := ∑ j,(g j)^2*SKFock.periodicOsc (Ω j) (∑ i,d i) 0
    (∫ x,(physicalCalendarRootForce (actualCalendarForceCoefficient Ω g) r x)^3 ∂P) =
      (-F)^3+3*v*(-F) := by
  dsimp only
  rw [←actual_calendar_modes_product_density hΩ d hd,
    physical_calendar_collective_cubic hΩ d hd,
    actual_calendar_collective_mean_exact hΩ g d hd sign r,
    actual_calendar_collective_variance_exact hΩ g d hd]

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.actual_calendar_physical_force_cubic
