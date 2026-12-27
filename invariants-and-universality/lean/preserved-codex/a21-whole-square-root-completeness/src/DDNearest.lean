import DDMass
import ADCellBudget

/-! For a reversed source period inside two adjacent target periods,
round the common displacement once in cell units. Every source cell
then has a target with the required overlap, regardless of the two
residues. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

def nearest (s D : ℤ) := (2*s+D)/(2*D)

theorem nearest_bounds {D : ℤ} (hd : 0 < D) (s : ℤ) :
    2*s-D < 2*D*nearest s D ∧ 2*D*nearest s D ≤ 2*s+D := by
  have hp : 0 < 2*D := by omega
  have he := Int.emod_add_mul_ediv (2*s+D) (2*D)
  have := Int.emod_nonneg (2*s+D) hp.ne'
  have := Int.emod_lt_of_pos (2*s+D) hp
  unfold nearest
  omega

theorem nearest_range {N D s : ℤ} (hd : 0 < D) (hl : N*D ≤ s) (hh : s < 2*N*D) :
    N ≤ nearest s D ∧ nearest s D ≤ 2*N := by
  have hu := nearest_bounds hd s
  constructor
  · by_contra! hn
    have he := mul_le_mul_of_nonneg_left (show nearest s D ≤ N-1 by omega) hd.le
    linarith
  by_contra! hn
  have he := mul_le_mul_of_nonneg_left (show 2*N+1 ≤ nearest s D by omega) hd.le
  linarith

theorem nearest_pivot {M q : ℕ} {a b i j d d' : ℤ} (hm : 0 < M) (hq : 0 < q)
    (hd : 0 ≤ d ∧ d ≤ q) (hd' : 0 ≤ d' ∧ d' ≤ q)
    (he : i+j+1 = nearest (1-a-b) (M*(q:ℤ))) :
    let K := pivot q (a+i*(M*(q:ℤ))+d) (b+j*(M*(q:ℤ))+d')
    (M:ℤ) ≤ 2*K+12 ∧ 2*K ≤ 3*(M:ℤ)+10 := by
  intro K
  have hq' : 0 < (q:ℤ) := by omega
  have hu := nearest_bounds (show 0 < M*(q:ℤ) by positivity) (1-a-b)
  rw [← he] at hu
  let z := 1-(a+i*(M*(q:ℤ))+d)-(b+j*(M*(q:ℤ))+d')
  have hf : z = z%q + (K+1)*q := by
    change z = z%q + (z/q-1+1)*q
    rw [sub_add_cancel,Int.emod_add_ediv_mul]
  have hf₁ := Int.emod_nonneg z hq'.ne'
  have hf₂ := Int.emod_lt_of_pos z hq'
  unfold z at hf hf₁ hf₂
  constructor
  · apply le_of_mul_le_mul_right _ hq'
    linarith
  apply le_of_mul_le_mul_right _ hq'
  linarith

end ToralAbC.Nested.Descent.Shift.Paired
