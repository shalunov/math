module

public import SKR102OriginalLabeledTape

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Micro Finset
open scoped ENNReal BigOperators
namespace SK
open PhysicalRenewal.Mehl

set_option backward.isDefEq.respectTransparency false

def originalTimeBox (β : ℝ) : Measure ℝ := volume.restrict (Ioo 0 β)
def originalTimeProduct (β : ℝ) (k : ℕ) : Measure (Fin k→ℝ) :=
  Measure.pi (fun _=>originalTimeBox β)

private instance originalTimeBox_finite (β : ℝ) : IsFiniteMeasure (originalTimeBox β) :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)

private instance originalTimeProduct_finite (β : ℝ) (k : ℕ) :
    IsFiniteMeasure (originalTimeProduct β k) := by unfold originalTimeProduct;infer_instance

private theorem originalBaseTape_finite (n : ℕ) (β : ℝ) (k : ℕ) :
    IsFiniteMeasure (baseTape n β k) := by
  induction k with
  | zero => rw [baseTape]; infer_instance
  | succ k ih =>
    let _ : IsFiniteMeasure (baseTape n β k) := ih
    change IsFiniteMeasure ((Measure.count : Measure (Fin n)).prod
      ((originalTimeBox β).prod (baseTape n β k)))
    infer_instance

private theorem original_box_tape_product_cons (β : ℝ) (k : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin k→ℝ) => Fin.cons z.1 z.2)
      ((originalTimeBox β).prod (originalTimeProduct β k)) (originalTimeProduct β (k+1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1)=>ℝ) 0
  have h : MeasurePreserving e (originalTimeProduct β (k+1))
      ((originalTimeBox β).prod (originalTimeProduct β k)) :=
    measurePreserving_piFinSuccAbove (fun _=>originalTimeBox β) 0
  have he : (e.symm : ℝ × (Fin k→ℝ) → (Fin (k+1)→ℝ)) =
      fun z=>Fin.cons z.1 z.2 := by
    funext z
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero',Equiv.coe_fn_mk]
  rw [←he]
  exact h.symm

private theorem original_box_tape_product_zero (β : ℝ) :
    originalTimeProduct β 0=Measure.dirac (Fin.elim0 : Fin 0→ℝ) := by
  ext S hS
  by_cases hs : (Fin.elim0 : Fin 0→ℝ)∈S
  · have he : S=univ := eq_univ_of_forall fun y=>by
      simpa [Subsingleton.elim y (Fin.elim0 : Fin 0→ℝ)] using hs
    rw [he]
    simp [originalTimeProduct]
  · have he : S=∅ := Set.eq_empty_iff_forall_notMem.mpr fun y=>by
      simpa [Subsingleton.elim y (Fin.elim0 : Fin 0→ℝ)] using hs
    simp [he]

/-- Independent counting of the literal *total-event site labels*
and physical Lebesgue box times. This recovers the actual
recursive baseTape, not a resampled local-site tape. -/
theorem r102_original_baseTape_lintegral_labels {n : ℕ} (β : ℝ) (k : ℕ)
    (F : Tape n k→ℝ≥0∞) (me : Measurable F) :
    ∫⁻ w,F w ∂baseTape n β k =
      ∑ l : Fin k→Fin n,∫⁻ a,F (r102LabeledTape k l a) ∂originalTimeProduct β k := by
  induction k with
  | zero =>
    rw [baseTape,lintegral_dirac' _ me,original_box_tape_product_zero]
    have h : Nonempty (Fin 0→Fin n) := ⟨Fin.elim0⟩
    have _ := h
    let _ : Unique (Fin 0→Fin n) := Unique.mk' _
    simp only [Fintype.sum_unique,r102LabeledTape,lintegral_const,measure_univ,mul_one]
  | succ k ih =>
    let _ : IsFiniteMeasure (baseTape n β k) := originalBaseTape_finite n β k
    let μ := originalTimeBox β
    let D := baseTape n β k
    let A := (Measure.count : Measure (Fin n))
    let K (l : Fin (k+1)→Fin n) := ∫⁻ a,F (r102LabeledTape (k+1) l a) ∂originalTimeProduct β (k+1)
    change ∫⁻ z,F z ∂A.prod (μ.prod D)=∑ l,K l
    rw [lintegral_prod _ me.aemeasurable,lintegral_count,tsum_fintype,
      ← (Fin.consEquiv (fun _ : Fin (k+1)=>Fin n)).sum_comp K,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    have mi : Measurable (fun z : ℝ×Tape n k=>F (i,z)) :=
      me.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ mi.aemeasurable]
    have e (t : ℝ) : ∫⁻ w,F (i,t,w) ∂D =
        ∑ l : Fin k→Fin n,∫⁻ a,F (i,t,r102LabeledTape k l a) ∂originalTimeProduct β k :=
      ih _ (me.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    simp_rw [e]
    rw [lintegral_finsetSum _ (fun l _=>?_)]
    · unfold K
      apply sum_congr rfl
      intro l _
      have ml : Measurable (fun z : ℝ×(Fin k→ℝ)=>F (i,z.1,r102LabeledTape k l z.2)) :=
        me.comp (measurable_const.prodMk (measurable_fst.prodMk ((r102_labeled_tape_meas k l).comp measurable_snd)))
      rw [← lintegral_prod _ ml.aemeasurable]
      exact (original_box_tape_product_cons β k).lintegral_comp
        (me.comp (r102_labeled_tape_meas (k+1) ((Fin.consEquiv (fun _ : Fin (k+1)=>Fin n)) (i,l))))
    · exact (me.comp (measurable_const.prodMk (measurable_fst.prodMk
        ((r102_labeled_tape_meas k l).comp measurable_snd)))).lintegral_prod_right'

private theorem r102_original_box_restrict_calendar (β : ℝ) (k : ℕ) :
    (originalTimeProduct β k).restrict (strictAbsoluteCalendar k β)=
      (volume : Measure (Fin k→ℝ)).restrict (strictAbsoluteCalendar k β) := by
  let S := strictAbsoluteCalendar k β
  let B := (Set.univ : Set (Fin k)).pi (fun _=>Ioo (0:ℝ) β)
  have hS : MeasurableSet S := strictAbsoluteCalendar_measurable _ _
  have hSB : S⊆B := fun _ hx=>fun i _=>((strictAbsoluteCalendar_iff _ _ _).mp hx).1 i
  have hB : (volume : Measure (Fin k→ℝ)).restrict B=originalTimeProduct β k := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi (μ:=(fun _ : Fin k=>(volume : Measure ℝ))) (fun _=>Ioo (0:ℝ) β)
  rw [←hB,Measure.restrict_restrict hS,inter_eq_left.mpr hSB]

/-- Exact uncut normalization on the existing original freeLoops.
The labels remain in each record and sitewise even parity is
the physical closure condition. No per-slab normalization is introduced. -/
theorem r102_original_freeLoops_lintegral_labels {n : ℕ} (Γ β : ℝ)
    (F : History n→ℝ≥0∞) (me : Measurable F) :
    ∫⁻ w,F w ∂freeLoops n Γ β =
      ENNReal.ofReal ((partition (basis (0 : Cube n→ℝ) Γ) β)⁻¹) *
      ∑' x : Cube n,∑' k : ℕ,ENNReal.ofReal (Γ^k) *
        ∑ l : Fin k→Fin n,∫⁻ a in strictAbsoluteCalendar k β,
          if (∀ j,Even (r102LabelHits l j)) then
            F (record x k (r102LabeledTape k l a)) else 0 := by
  rw [freeLoops,gibbsLoops,lintegral_smul_measure,loopMass,lintegral_sum_measure]
  congr 1
  apply tsum_congr
  intro x
  rw [fromStart,lintegral_sum_measure]
  apply tsum_congr
  intro k
  rw [batch,lintegral_map me (measurable_record x k)]
  change (∫⁻ a,(F ∘ record x k) a ∂(baseTape n β k).withDensity (closedWeight 0 Γ β x k))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ (closed_meas _ _ _ _ _)
    (me.comp (measurable_record x k))]
  rw [r102_original_baseTape_lintegral_labels β k _
    ((closed_meas _ _ _ _ _).mul (me.comp (measurable_record x k))),mul_sum]
  apply sum_congr rfl
  intro l _
  let s := strictAbsoluteCalendar k β
  have mS : MeasurableSet s := strictAbsoluteCalendar_measurable _ _
  let A : (Fin k→ℝ)→ℝ≥0∞ :=
    fun a=>if (∀ j,Even (r102LabelHits l j)) then F (record x k (r102LabeledTape k l a)) else 0
  have ma : Measurable A := by
    unfold A
    split
    · exact (me.comp (measurable_record x k)).comp (r102_labeled_tape_meas k l)
    · exact measurable_const
  have he (a : Fin k→ℝ) :
      (closedWeight (0 : Cube n→ℝ) Γ β x k * (F ∘ record x k))
          (r102LabeledTape k l a) =
        s.indicator (fun a=>ENNReal.ofReal (Γ^k)*A a) a := by
    change closedWeight (0 : Cube n→ℝ) Γ β x k (r102LabeledTape k l a) * F _
      = s.indicator _ a
    unfold closedWeight
    by_cases hh : a∈s
    · rw [indicator_of_mem hh]
      have iffP := r102_labeled_finish_iff_even x l a
      by_cases par : ∀ j,Even (r102LabelHits l j)
      · rw [if_pos (iffP.mpr par),density_formula _ ((r102_labeled_valid_calendar _ _ _).mpr hh)]
        simp [A,par]
      · rw [if_neg (fun h=>par (iffP.mp h))]
        simp [A,par]
    · rw [indicator_of_notMem hh,density_support _ (mt (r102_labeled_valid_calendar _ _ _).mp hh)]
      simp
  rw [lintegral_congr he,lintegral_indicator mS,r102_original_box_restrict_calendar,
    lintegral_const_mul _ ma]

end SK

#print axioms SK.r102_original_baseTape_lintegral_labels
#print axioms SK.r102_original_freeLoops_lintegral_labels

