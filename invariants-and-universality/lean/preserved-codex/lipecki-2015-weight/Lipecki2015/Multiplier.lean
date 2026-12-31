import Lipecki2015.Variation
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S]

variable (b : X → ℝ≥0∞) (p : S → X) (n : ℕ)

def capped (v : Measure S) [IsFiniteMeasure v] : SignedMeasure S :=
  @Measure.toSignedMeasure _ _ _ (cut_finite v b p n)

theorem capped_add (v w : Measure S) [IsFiniteMeasure v] [IsFiniteMeasure w] :
    capped b p n (v+w) = capped b p n v + capped b p n w := by
  let := cut_finite v b p n
  let := cut_finite w b p n
  let := cut_finite (v+w) b p n
  unfold capped
  rw [← Measure.toSignedMeasure_add]
  exact Measure.toSignedMeasure_congr (withDensity_add_measure _ _ _)

theorem capped_smul (v : Measure S) [IsFiniteMeasure v] (r : ℝ≥0) :
    capped b p n (r • v) = (r : ℝ) • capped b p n v := by
  let := cut_finite v b p n
  let := cut_finite (r • v) b p n
  unfold capped
  rw [← NNReal.smul_def,← Measure.toSignedMeasure_smul]
  apply Measure.toSignedMeasure_congr
  rw [← Measure.coe_nnreal_smul,withDensity_smul_measure,Measure.coe_nnreal_smul]

def splitCut (s : SignedMeasure S) : SignedMeasure S :=
  capped b p n s.toJordanDecomposition.posPart - capped b p n s.toJordanDecomposition.negPart

theorem splitCut_sub (v w : Measure S) [IsFiniteMeasure v] [IsFiniteMeasure w] :
    splitCut b p n (v.toSignedMeasure-w.toSignedMeasure) = capped b p n v - capped b p n w := by
  let j := (v.toSignedMeasure-w.toSignedMeasure).toJordanDecomposition
  have q : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
      v.toSignedMeasure-w.toSignedMeasure := SignedMeasure.toSignedMeasure_toJordanDecomposition _
  rw [sub_eq_sub_iff_add_eq_add,← Measure.toSignedMeasure_add,← Measure.toSignedMeasure_add,
    Measure.toSignedMeasure_eq_toSignedMeasure_iff] at q
  change capped b p n j.posPart - capped b p n j.negPart = _
  rw [sub_eq_sub_iff_add_eq_add,← capped_add,← capped_add]
  congr 1

theorem represent_signed (s : SignedMeasure S) :
    ∃ (v w : Measure S) (_ : IsFiniteMeasure v) (_ : IsFiniteMeasure w),
      s = v.toSignedMeasure - w.toSignedMeasure :=
  ⟨_,_,_,_,(SignedMeasure.toSignedMeasure_toJordanDecomposition s).symm⟩

theorem splitCut_real (s : SignedMeasure S) (a : ℝ) :
    splitCut b p n (a • s) = a • splitCut b p n s := by
  obtain ⟨v,w,hv,hw,rfl⟩ := represent_signed s
  rw [splitCut_sub]
  have pos (v w : Measure S) [IsFiniteMeasure v] [IsFiniteMeasure w] (r : ℝ≥0) :
      splitCut b p n ((r : ℝ) • (v.toSignedMeasure-w.toSignedMeasure)) =
        (r : ℝ) • (capped b p n v - capped b p n w) := by
    rw [smul_sub,← NNReal.smul_def,← NNReal.smul_def,← Measure.toSignedMeasure_smul,
      ← Measure.toSignedMeasure_smul,splitCut_sub,capped_smul,capped_smul,smul_sub]
  rcases le_total 0 a with ha | ha
  · exact pos v w ⟨a,ha⟩
  · have t := pos w v ⟨-a,neg_nonneg.mpr ha⟩
    change splitCut b p n ((-a) • (w.toSignedMeasure-v.toSignedMeasure)) =
      (-a) • (capped b p n w - capped b p n v) at t
    have eq (x y : SignedMeasure S) : (-a) • (x - y) = a • (y - x) := by
      calc
        _ = -(a • (x-y)) := neg_smul a (x-y)
        _ = a • (-(x-y)) := (smul_neg a (x-y)).symm
        _ = _ := by rw [neg_sub]
    rwa [eq,eq] at t

def cutOp : SignedMeasure S →ₗ[ℝ] SignedMeasure S where
  toFun := splitCut b p n
  map_add' s t := by
    obtain ⟨v,w,hv,hw,rfl⟩ := represent_signed s
    obtain ⟨u,r,hu,hr,rfl⟩ := represent_signed t
    rw [splitCut_sub,splitCut_sub,sub_add_sub_comm,← Measure.toSignedMeasure_add,
      ← Measure.toSignedMeasure_add,splitCut_sub,capped_add,capped_add,sub_add_sub_comm]
  map_smul' a s := splitCut_real b p n s a

theorem cutOp_pos (v : Measure S) [IsFiniteMeasure v] :
    cutOp b p n v.toSignedMeasure = capped b p n v := by
  have t := splitCut_sub b p n v 0
  have z : capped b p n (0 : Measure S) = 0 := by
    let := cut_finite (0 : Measure S) b p n
    unfold capped
    rw [← Measure.toSignedMeasure_zero]
    apply Measure.toSignedMeasure_congr
    simp
  change splitCut b p n _ = _
  simpa only [Measure.toSignedMeasure_zero,sub_zero,z] using t

theorem cutOp_norm (s : SignedMeasure S) :
    (cutOp b p n s).totalVariation.real univ ≤ n * s.totalVariation.real univ := by
  let v := s.toJordanDecomposition.posPart
  let w := s.toJordanDecomposition.negPart
  let := cut_finite v b p n
  let := cut_finite w b p n
  change ((v.withDensity (cut b n ∘ p)).toSignedMeasure -
    (w.withDensity (cut b n ∘ p)).toSignedMeasure).totalVariation.real univ ≤
    n * (v+w).real univ
  rw [measureReal_def,variation_eq,measureReal_def,← ENNReal.toReal_natCast,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (by finiteness)
  rw [Measure.add_apply,mul_add]
  apply add_le_add
  · exact ((Measure.sub_le _).trans (cut_le v b p n _))
  · exact ((Measure.sub_le _).trans (cut_le w b p n _))

end Lipecki2015
