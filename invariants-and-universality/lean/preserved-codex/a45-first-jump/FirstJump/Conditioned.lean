import PrintedClassHitTestIncidence843

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word rawCylinder rawCylinder_closed rawCylinder_eq)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_open)

namespace FirstJump.Attainment
noncomputable section

/-- The uniform law on one nonempty prefix cell. -/
def conditioned (p : Word) : Measure Tape :=
  (fairHaar (rawCylinder p))⁻¹ • fairHaar.restrict (rawCylinder p)

theorem cell_pos (p : Word) : 0 < fairHaar.real (rawCylinder p) := by
  have : Measure.IsOpenPosMeasure fairHaar := by unfold fairHaar; infer_instance
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ((rawCylinder_open _).measure_pos _ _).ne'
  rw [rawCylinder_eq]
  exact ⟨fun i => if h : i < p.length then p[i] else false,
    mem_iInter.mpr (fun i => dite_eq_left i.isLt)⟩

instance (p : Word) : IsProbabilityMeasure (conditioned p) := by
  constructor
  rw [conditioned,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (fun e => (cell_pos p).ne'
    (by rw [measureReal_def,e,ENNReal.toReal_zero])) (measure_ne_top _ _)

theorem conditioned_real (p : Word) (A : Set Tape) :
    (conditioned p).real A = fairHaar.real (A ∩ rawCylinder p) / fairHaar.real (rawCylinder p) := by
  simp only [conditioned,measureReal_def,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply' (rawCylinder_closed p).measurableSet,ENNReal.toReal_mul,
    ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]

theorem conditioned_ac (p : Word) : conditioned p ≪ fairHaar := by
  intro A h
  rw [conditioned,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply' (rawCylinder_closed p).measurableSet,
    measure_mono_null inter_subset_left h,mul_zero]

end
end FirstJump.Attainment
