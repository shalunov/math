import IU11121Codes
import IU11121Interval

/-! Omission and block tests for the actual countably supported product.
Parameters can depend measurably on all the retained coordinates. The
indices of a block must be fixed independently of the sampled values. -/
open Set MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal
namespace IU11121.Carlson
variable {J X K : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

noncomputable abbrev law (J : Type) := Measure.infinitePi (fun _ : J => μ)

theorem fresh_joint (s : Set J) {b : K → J} (inj : Injective b)
    (fresh : ∀ k, b k ∉ s) :
    (law μ J).map (fun x => (s.domRestrict x, x ∘ b)) = (law μ s).prod (law μ K) := by
  have joint : iIndepFun (fun i (x : J → X) => x i) (law μ J) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have dis : Disjoint s (range b) := by
    apply disjoint_left.mpr
    rintro _ h ⟨k,rfl⟩
    exact fresh k h
  have a := joint.indepFun_set s (range b) dis (fun i => measurable_pi_apply i)
  let rearrange (x : range b → X) (k : K) := x ⟨b k,k,rfl⟩
  have m : Measurable rearrange := Measurable.of_eval fun _ => measurable_pi_apply _
  have indep : IndepFun s.domRestrict (fun x : J → X => x ∘ b) (law μ J) :=
    a.comp measurable_id m
  have mb : Measurable (fun x : J → X => x ∘ b) := Measurable.of_eval fun _ => measurable_pi_apply _
  rw [indep.map_prod_eq_prod_map_map s.measurable_restrict.aemeasurable mb.aemeasurable,
    Measure.infinitePi_map_restrict']
  exact congrArg _ (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : J => μ) inj)

theorem omitted_joint (s : Set J) {j : J} (hj : j ∉ s) :
    (law μ J).map (fun x => (s.domRestrict x, x j)) = (law μ s).prod μ := by
  have a : iIndepFun (fun i (x : J → X) => x i) (law μ J) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have indep : IndepFun s.domRestrict (fun x : J → X => x j) (law μ J) :=
    (a.indepFun_set s {j} (disjoint_singleton_right.mpr hj)
      (fun i => measurable_pi_apply i)).comp measurable_id (measurable_pi_apply (⟨j,rfl⟩ : ↥({j} : Set J)))
  rw [indep.map_prod_eq_prod_map_map s.measurable_restrict.aemeasurable
    (measurable_pi_apply j).aemeasurable,Measure.infinitePi_map_restrict',Measure.infinitePi_map_eval]

theorem never_hits {S : Set X} (mS : MeasurableSet S) (pos : μ S ≠ 0) :
    law μ ℕ {v | ∀ n, v n ∉ S} = 0 := by
  let t (n : ℕ) := (↑(Finset.range n) : Set ℕ).pi (fun _ => Sᶜ)
  have law_t (n : ℕ) : law μ ℕ (t n) = (μ Sᶜ)^n := by
    rw [Measure.infinitePi_pi (fun _ => μ) (s := Finset.range n)
      (t := fun _ => Sᶜ) (fun _ _ => mS.compl),Finset.prod_const,Finset.card_range]
  have small : μ Sᶜ < 1 := by
    rw [prob_compl_eq_one_sub mS]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero pos
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one small) ?_) bot_le
  refine Eventually.of_forall fun n => ?_
  rw [← law_t]
  exact measure_mono (fun v hv i _ => hv i)

theorem omit_null (s : Set J) {j : J} (hj : j ∉ s)
    {D : Set ((s → X) × X)} (mD : MeasurableSet D) :
    law μ J {x | μ (Prod.mk (s.domRestrict x) ⁻¹' D) = 0 ∧ (s.domRestrict x,x j) ∈ D} = 0 := by
  let E := {z : (s → X) × X | μ (Prod.mk z.1 ⁻¹' D) = 0 ∧ z ∈ D}
  have me : MeasurableSet E :=
    (((measurable_measure_prodMk_left (ν := μ) mD).comp measurable_fst)
      (measurableSet_singleton 0)).inter mD
  change law μ J ((fun x => (s.domRestrict x,x j)) ⁻¹' E) = 0
  rw [← Measure.map_apply (s.measurable_restrict.prodMk (measurable_pi_apply j)) me,
    omitted_joint μ s hj, Measure.prod_apply me]
  apply lintegral_eq_zero_iff (measurable_measure_prodMk_left me) |>.mpr
  refine Eventually.of_forall fun x => ?_
  change μ (Prod.mk x ⁻¹' E) = 0
  by_cases h : μ (Prod.mk x ⁻¹' D) = 0
  · exact measure_mono_null (fun y hy => hy.2) h
  · rw [show Prod.mk x ⁻¹' E = ∅ from eq_empty_iff_forall_notMem.mpr
      (fun y hy => h hy.1),measure_empty]

theorem fresh_block (s : Set J) {b : ℕ → J} (inj : Injective b) (fresh : ∀ n, b n ∉ s)
    {D : Set ((s → X) × X)} (mD : MeasurableSet D) :
    law μ J {x | μ (Prod.mk (s.domRestrict x) ⁻¹' D) ≠ 0 ∧
        ∀ n, (s.domRestrict x,x (b n)) ∉ D} = 0 := by
  let E := {z : (s → X) × (ℕ → X) | μ (Prod.mk z.1 ⁻¹' D) ≠ 0 ∧ ∀ n, (z.1,z.2 n) ∉ D}
  have me : MeasurableSet E := by
    have a : MeasurableSet {z : (s → X) × (ℕ → X) | ∀ n, (z.1,z.2 n) ∉ D} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter (fun n => mD.compl.preimage
        (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)))
    exact (((measurable_measure_prodMk_left (ν := μ) mD).comp measurable_fst)
      (measurableSet_singleton 0).compl).inter a
  have mb : Measurable (fun x : J → X => x ∘ b) := Measurable.of_eval fun _ => measurable_pi_apply _
  change law μ J ((fun x => (s.domRestrict x,x ∘ b)) ⁻¹' E) = 0
  rw [← Measure.map_apply (s.measurable_restrict.prodMk mb) me,
    fresh_joint μ s inj fresh,Measure.prod_apply me]
  apply lintegral_eq_zero_iff (measurable_measure_prodMk_left me) |>.mpr
  refine Eventually.of_forall fun x => ?_
  change law μ ℕ (Prod.mk x ⁻¹' E) = 0
  by_cases h : μ (Prod.mk x ⁻¹' D) = 0
  · rw [show Prod.mk x ⁻¹' E = ∅ from eq_empty_iff_forall_notMem.mpr
      (fun y hy => hy.1 h),measure_empty]
  · exact measure_mono_null (fun y hy => hy.2) (never_hits μ (measurable_prodMk_left mD) h)

#print axioms fresh_block
#print axioms omit_null
end IU11121.Carlson
