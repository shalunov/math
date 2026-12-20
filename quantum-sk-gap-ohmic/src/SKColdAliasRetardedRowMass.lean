module
public import SKColdPhysicalColdCrop
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold

/-- Actual time measure of one retained alias tag; it is a restriction of
the interaction window, not a rescaled artificial point measure. -/
def physicalTagTime {V : Type} (tag : ℝ→V) (T : ℝ) (a : V) : Measure ℝ :=
  (freeTime T).restrict (tag ⁻¹' {a})

instance physicalTagTimeFinite {V : Type} (tag : ℝ→V) (T : ℝ) (a : V) :
    IsFiniteMeasure (physicalTagTime tag T a) := by
  unfold physicalTagTime
  infer_instance

theorem circleCellTagTime_le_step {β T : ℝ} (hβ : 0<β) (hT : T<β/2)
    {m : ℕ} (hFine : ∀ t∈Icc (-T) T,(circleCellIndex β m t).val<m+1) (a : Fin (m+1)) :
    physicalTagTime (circleCellTag β m) T a univ≤ENNReal.ofReal (circleCellStep β m) := by
  let I := circleCellSite β m a.castSucc
  let h := circleCellStep β m
  have hID (t : ℝ) (ht : t∈Icc (-T) T) (ha : circleCellTag β m t=a) :
      circleCellIndex β m t=a.castSucc := by
    apply Fin.ext
    have hcl := hFine t ht
    have h := congrArg Fin.val ha
    simpa only [circleCellTag,circleDropTerminal,dif_pos hcl,Fin.val_castSucc] using h
  have hSubset : (circleCellTag β m ⁻¹' {a})∩Icc (-T) T ⊆ Icc (I-h) I := by
    intro t ht
    have ht' : t∈Icc (-β/2) (β/2) := ⟨by linarith [ht.2.1],by linarith [ht.2.2]⟩
    have hq := circleCellSample_bracket hβ m ht'
    rw [hID t ht.2 ht.1] at hq
    exact ⟨by dsimp [I,h]; linarith [hq.2],hq.1⟩
  have hM : MeasurableSet (circleCellTag β m ⁻¹' {a}) :=
    circleCellTag_meas β m (measurableSet_singleton a)
  rw [physicalTagTime,Measure.restrict_apply_univ,freeTime,Measure.restrict_apply hM]
  refine (measure_mono hSubset).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  dsimp [h]
  ring

private theorem sampleRetardedTerm_int_rows {V : Type} [MeasurableSpace V]
    [MeasurableSingletonClass V] {tag : ℝ→V} (ht : Measurable tag)
    (T : ℝ) {K : ℝ→ℝ} {B : ℝ} (hK : Measurable K) (hB : 0≤B)
    (hKb : ∀ u,|K u|≤B) (a b : V) :
    Integrable (sampleRetardedTerm tag K a b) ((freeTime T).prod (freeTime T)) := by
  have hMeas : MeasurableSet (sampleRetardedLabel tag a b) :=
    (ht (measurableSet_singleton a)).prod (ht (measurableSet_singleton b))
  refine (integrable_const B).mono'
    (((hK.comp (measurable_fst.sub measurable_snd)).indicator hMeas).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs]
    by_cases h : q∈sampleRetardedLabel tag a b
    · rw [sampleRetardedTerm,indicator_of_mem h]; exact hKb _
    · rw [sampleRetardedTerm,indicator_of_notMem h,abs_zero]; exact hB

private theorem sampleRetardedMatrix_ofReal_pair {V : Type} [MeasurableSpace V]
    [MeasurableSingletonClass V] {tag : ℝ→V} (ht : Measurable tag)
    (T : ℝ) {K : ℝ→ℝ} {B : ℝ} (hK : Measurable K) (hB : 0≤B)
    (hKb : ∀ u,|K u|≤B) (hn : ∀ u,0≤K u) (a b : V) :
    ENNReal.ofReal (2*sampleRetardedMatrix tag T K a b)=
      ∫⁻ q,ENNReal.ofReal (K (q.1-q.2)) ∂(physicalTagTime tag T a).prod (physicalTagTime tag T b) := by
  have hA : MeasurableSet (sampleRetardedLabel tag a b) :=
    (ht (measurableSet_singleton a)).prod (ht (measurableSet_singleton b))
  have hn' (q : ℝ×ℝ) : 0≤sampleRetardedTerm tag K a b q := by
    by_cases h : q∈sampleRetardedLabel tag a b
    · rw [sampleRetardedTerm,indicator_of_mem h]; exact hn _
    · rw [sampleRetardedTerm,indicator_of_notMem h]
  rw [sampleRetardedMatrix,show ∀ r : ℝ,2*(r/2)=r by intro r; ring,
    ofReal_integral_eq_lintegral_ofReal (sampleRetardedTerm_int_rows ht T hK hB hKb a b)
      (Eventually.of_forall hn'),physicalTagTime,physicalTagTime,Measure.prod_restrict,
    show (tag ⁻¹' {a})×ˢ(tag ⁻¹' {b})=sampleRetardedLabel tag a b from rfl,
    ←lintegral_indicator hA]
  apply lintegral_congr
  intro q
  by_cases h : q∈sampleRetardedLabel tag a b
  · rw [sampleRetardedTerm,indicator_of_mem h,indicator_of_mem h]
  · rw [sampleRetardedTerm,indicator_of_notMem h,indicator_of_notMem h,ENNReal.ofReal_zero]

/-- A finite tag partition exhausts precisely the retained physical
integration variable. This is the finite measure identity, not a bound. -/
theorem physicalTagTime_lintegral_sum {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {tag : ℝ→V} (ht : Measurable tag) (T : ℝ)
    {F : ℝ→ℝ≥0∞} (hF : Measurable F) :
    (∑ b : V,∫⁻ t,F t ∂physicalTagTime tag T b)=∫⁻ t,F t ∂freeTime T := by
  simp_rw [physicalTagTime,←lintegral_indicator (ht (measurableSet_singleton _))]
  rw [←lintegral_finsetSum _ (fun b _=>hF.indicator (ht (measurableSet_singleton b)))]
  apply lintegral_congr
  intro t
  rw [Finset.sum_eq_single (tag t)]
  · rw [indicator_of_mem (show t∈tag ⁻¹' {tag t} from rfl)]
  · intro b _ hb
    apply indicator_of_notMem
    intro e
    exact hb (Eq.symm (show tag t=b from e))
  · simp

private theorem physicalTagTime_matrix_row {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {tag : ℝ→V} (ht : Measurable tag) (T : ℝ)
    {F : ℝ×ℝ→ℝ≥0∞} (hF : Measurable F) (χ : ℝ≥0∞)
    (hMarg : ∀ u,(∫⁻ v,F (u,v) ∂freeTime T)≤χ) (a : V) :
    (∑ b : V,∫⁻ q,F q ∂(physicalTagTime tag T a).prod (physicalTagTime tag T b))≤
      χ*physicalTagTime tag T a univ := by
  simp_rw [lintegral_prod F hF.aemeasurable]
  rw [←lintegral_finsetSum _ (fun b _=>hF.lintegral_prod_right')]
  calc
    _ ≤ ∫⁻ _u,χ ∂physicalTagTime tag T a := by
      apply lintegral_mono
      intro u
      change (∑ b : V,∫⁻ v,F (u,v) ∂physicalTagTime tag T b)≤χ
      have hMeas : Measurable (fun v : ℝ=>F (u,v)) := hF.comp (measurable_const.prodMk measurable_id)
      rw [physicalTagTime_lintegral_sum ht T hMeas]
      exact hMarg u
    _ = _ := lintegral_const χ

/-- Exact two-orientation interaction row budget for arbitrary bounded
nonnegative integrable original bath, including non-even inputs. The two
physical half-normalized terms give exactly χ, not 2χ. -/
theorem sampleRetardedMatrix_combined_row_le {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {tag : ℝ→V} (ht : Measurable tag) (T : ℝ)
    {h B : ℝ} (hh : 0<h) {K : ℝ→ℝ} (hK : Measurable K) (hI : Integrable K)
    (hB : 0≤B) (hKb : ∀ u,|K u|≤B) (hn : ∀ u,0≤K u)
    (hTag : ∀ a,physicalTagTime tag T a univ≤ENNReal.ofReal h) (a : V) :
    (∑ b : V,(sampleRetardedMatrix tag T K a b+sampleRetardedMatrix tag T K b a)/h)≤∫ u,K u := by
  let F : ℝ×ℝ→ℝ≥0∞ := fun q=>ENNReal.ofReal (K (q.1-q.2))
  let k : ℝ := ∫ u,K u
  have hk : 0≤k := integral_nonneg hn
  have hF : Measurable F := (hK.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hm₁ (u : ℝ) : (∫⁻ v,F (u,v) ∂freeTime T)≤ENNReal.ofReal k := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
    change (∫⁻ v,ENNReal.ofReal (K (u-v)))=ENNReal.ofReal k
    exact (lintegral_sub_left_eq_self (μ:=volume) (fun x : ℝ=>ENNReal.ofReal (K x)) u).trans
      (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)).symm
  have hm₂ (u : ℝ) : (∫⁻ v,F (v,u) ∂freeTime T)≤ENNReal.ofReal k := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
    change (∫⁻ v,ENNReal.ofReal (K (v-u)))=ENNReal.ofReal k
    exact (lintegral_sub_right_eq_self (μ:=volume) (fun x : ℝ=>ENNReal.ofReal (K x)) u).trans
      (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)).symm
  have hRow : (∑ b : V,2*sampleRetardedMatrix tag T K a b)≤h*k := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh.le hk)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun b _=>mul_nonneg (by norm_num) (sampleRetardedMatrix_nonneg tag T hn a b)),
      ENNReal.ofReal_mul hh.le,mul_comm]
    simp_rw [sampleRetardedMatrix_ofReal_pair ht T hK hB hKb hn]
    exact (physicalTagTime_matrix_row ht T hF _ hm₁ a).trans (mul_le_mul_of_nonneg_left (hTag a) (show (0:ℝ≥0∞)≤ENNReal.ofReal k from zero_le))
  have hCol : (∑ b : V,2*sampleRetardedMatrix tag T K b a)≤h*k := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh.le hk)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun b _=>mul_nonneg (by norm_num) (sampleRetardedMatrix_nonneg tag T hn b a)),
      ENNReal.ofReal_mul hh.le,mul_comm]
    simp_rw [sampleRetardedMatrix_ofReal_pair ht T hK hB hKb hn]
    change (∑ b : V,∫⁻ q,F q ∂(physicalTagTime tag T b).prod (physicalTagTime tag T a))≤_
    have hh' (b : V) :
        (∫⁻ q,F q ∂(physicalTagTime tag T b).prod (physicalTagTime tag T a))=
          ∫⁻ q,F q.swap ∂(physicalTagTime tag T a).prod (physicalTagTime tag T b) := by
      rw [lintegral_prod_swap]
    simp_rw [hh']
    exact (physicalTagTime_matrix_row ht T (hF.comp measurable_swap) _ hm₂ a).trans
      (mul_le_mul_of_nonneg_left (hTag a) (show (0:ℝ≥0∞)≤ENNReal.ofReal k from zero_le))
  rw [←Finset.sum_div,Finset.sum_add_distrib]
  apply (div_le_iff₀ hh).mpr
  rw [←Finset.mul_sum] at hRow hCol
  linarith only [hRow,hCol]

end SKCold
end
#print axioms SKCold.circleCellTagTime_le_step
#print axioms SKCold.physicalTagTime_lintegral_sum
#print axioms SKCold.sampleRetardedMatrix_combined_row_le
