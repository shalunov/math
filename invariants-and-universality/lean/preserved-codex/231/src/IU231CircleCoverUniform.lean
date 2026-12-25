import IUPrimeExtensionColumns
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! Least-Supports.tex, lines 623–630. The circle is represented by
the half-open unit interval with its uniform probability. A translate
of a threshold interval can cross the seam at most once. -/

open Set Function Filter MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical ENNReal
namespace InvariantsUniversality.Resampling
noncomputable section

def circleUniform : Measure ℝ := volume.restrict (Ico 0 1)

instance circleUniform_prob : IsProbabilityMeasure circleUniform :=
  ⟨by simp [circleUniform]⟩

/-- Addition modulo one for two representatives in the unit interval. -/
def circleShift (t u : ℝ) : ℝ := if u+t < 1 then u+t else u+t-1

theorem circleShift_measurable (t : ℝ) : Measurable (circleShift t) :=
  Measurable.ite (measurableSet_lt (measurable_id.add measurable_const) measurable_const)
    (measurable_id.add measurable_const) ((measurable_id.add measurable_const).sub measurable_const)

/-- The translated strict threshold has its prescribed probability,
including thresholds zero and one. -/
theorem circleShift_threshold {q t : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    circleUniform.real {u | circleShift t u < q} = q := by
  unfold circleUniform
  rw [measureReal_restrict_apply (measurableSet_lt (circleShift_measurable t) measurable_const)]
  obtain ⟨h0,h1⟩ := hq
  obtain ⟨ht0,ht1⟩ := ht
  by_cases le : q ≤ t
  · have eq : {u | circleShift t u < q} ∩ Ico 0 1 = Ico (1-t) (1-t+q) := by
      ext u
      simp only [mem_inter_iff,mem_ofPred_eq,mem_Ico,circleShift]
      split <;> constructor
      · rintro ⟨h,_⟩
        linarith
      · rintro ⟨h,_⟩
        linarith
      · rintro ⟨h,_⟩
        constructor <;> linarith
      · rintro ⟨h,k⟩
        refine ⟨?_,?_,?_⟩ <;> linarith
    rw [eq,Real.volume_real_Ico_of_le (by linarith)]
    ring
  · have eq : {u | circleShift t u < q} ∩ Ico 0 1 = Ico 0 (q-t) ∪ Ico (1-t) 1 := by
      ext u
      simp only [mem_inter_iff,mem_ofPred_eq,mem_Ico,mem_union,circleShift]
      split <;> constructor
      · rintro ⟨h,l,_⟩
        exact Or.inl ⟨l,by linarith⟩
      · rintro (⟨l,k⟩|⟨l,k⟩)
        · refine ⟨?_,l,?_⟩ <;> linarith
        · linarith
      · rintro ⟨_,_,h⟩
        exact Or.inr ⟨by linarith,h⟩
      · rintro (⟨l,k⟩|⟨l,k⟩)
        · linarith
        · refine ⟨?_,?_,k⟩ <;> linarith
    have dj : Disjoint (Ico 0 (q-t)) (Ico (1-t) 1) := by
      apply disjoint_left.mpr
      rintro u ⟨_,h⟩ ⟨k,_⟩
      linarith
    rw [eq,measureReal_union dj measurableSet_Ico (by simp) (by simp),
      Real.volume_real_Ico_of_le (by linarith),Real.volume_real_Ico_of_le (by linarith)]
    ring

/-- One label of the printed translated sample, with all bits outside
the given coordinate set forced to be false. -/
def circleBit (a : Set ℕ) (ν : ℕ → Measure Bool) (t : ℝ) (n : ℕ) (u : ℝ) : Bool :=
  @decide (n ∈ a ∧ circleShift t u < (ν n).real {true}) (Classical.propDecidable _)

theorem circleBit_measurable (a : Set ℕ) (ν : ℕ → Measure Bool) (t : ℝ) (n : ℕ) :
    Measurable (circleBit a ν t n) := by
  apply measurable_bit_code (P := fun u => n ∈ a ∧ circleShift t u < (ν n).real {true})
  by_cases h : n ∈ a
  · simp only [h,true_and]
    exact measurableSet_lt (circleShift_measurable t) measurable_const
  · simp [h]

theorem circleBit_law (a : Set ℕ) (ν : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (ν n)]
    (hoff : ∀ n ∉ a, ν n {true} = 0) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    circleUniform.map (circleBit a ν t n) = ν n := by
  have m := circleBit_measurable a ν t n
  have pos : (circleUniform.map (circleBit a ν t n)).real {true} = (ν n).real {true} := by
    rw [measureReal_def,Measure.map_apply m (measurableSet_singleton true)]
    change circleUniform.real ((circleBit a ν t n) ⁻¹' {true}) = _
    by_cases h : n ∈ a
    · have eq : (circleBit a ν t n) ⁻¹' {true} = {u | circleShift t u < (ν n).real {true}} := by
        ext u
        simp [circleBit,h]
      rw [eq]
      exact circleShift_threshold ⟨measureReal_nonneg,measureReal_le_one⟩ ht
    · have eq : (circleBit a ν t n) ⁻¹' {true} = ∅ := by ext u; simp [circleBit,h]
      simp [eq,measureReal_def,hoff n h]
  apply ext_iff_measureReal_singleton.mpr
  rintro (_|_)
  · have eq : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [eq,probReal_compl_eq_one_sub (measurableSet_singleton true),
      probReal_compl_eq_one_sub (measurableSet_singleton true),pos]
  · exact pos

end

#print axioms circleShift_threshold
#print axioms circleBit_law

end InvariantsUniversality.Resampling
