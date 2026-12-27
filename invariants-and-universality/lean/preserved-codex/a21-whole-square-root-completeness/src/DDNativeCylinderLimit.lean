import DDNativeBoundaryUnion
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
set_option warningAsError true
open MeasureTheory Set Filter
open scoped Topology symmDiff
namespace ToralAbC.Nested.DualGauge.Native
theorem measure_disagreement_tendsto_zero {X A : Type} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableEq A] {μ : Measure X} [IsFiniteMeasure μ]
    {L : ℕ → X → A} {P : X → A} (hm : ∀ n, Measurable (L n)) (hp : Measurable P)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, L n x = P x) :
    Tendsto (fun n => μ {x | L n x ≠ P x}) atTop (𝓝 0) := by
  let D := fun n => {x | L n x ≠ P x}
  let U := fun n => ⋃ k : ℕ, ⋃ _ : n ≤ k, D k
  have hmD (n : ℕ) : MeasurableSet (D n) := (measurableSet_eq_fun (hm n) hp).compl
  have hmU (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hmD k
  have hd : Antitone U := by
    intro m n hmn x hx
    obtain ⟨k,hk,hxk⟩ : ∃ k, n ≤ k ∧ x ∈ D k := by simpa [U] using hx
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hmn.trans hk,hxk⟩⟩
  have hzero : μ (⋂ n, U n) = 0 := by
    change μ {x | x ∈ ⋂ n, U n} = 0
    have hs : {x | x ∈ ⋂ n, U n} = {x | ¬ (x ∉ ⋂ n, U n)} := by ext x; simp
    rw [hs, ← ae_iff]
    filter_upwards [h] with x hx
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx
    intro hall
    have hxU := mem_iInter.mp hall n
    obtain ⟨k,hk,hxk⟩ : ∃ k, n ≤ k ∧ x ∈ D k := by simpa [U] using hxU
    exact hxk (hn k hk)
  have hT := tendsto_measure_iInter_atTop
    (fun n => (hmU n).nullMeasurableSet (μ := μ)) hd
    ⟨0,measure_ne_top μ (U 0)⟩
  rw [hzero] at hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _ => zero_le) (fun n => measure_mono fun _ hx =>
      mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hx⟩⟩)
theorem moving_label_preimage {X A : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [R1Space X] [MeasurableSpace A] [MeasurableEq A] [MeasurableSingletonClass A]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {L : ℕ → X → A} {P : X → A} (hm : ∀ n, Measurable (L n)) (hp : Measurable P)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, L n x = P x)
    {F : ℕ → C(X,X)} {f : C(X,X)} (hF : ∀ n, MeasurePreserving (F n) μ μ)
    (hf : MeasurePreserving f μ μ) (hTf : Tendsto F atTop (𝓝 f)) (a : A) :
    Tendsto (fun n => μ (((F n) ⁻¹' (L n ⁻¹' {a})) ∆ (f ⁻¹' (P ⁻¹' {a})))) atTop (𝓝 0) := by
  have hD := measure_disagreement_tendsto_zero hm hp h
  have hpA := hp (measurableSet_singleton a)
  have hG := tendsto_measure_symmDiff_preimage_nhds_zero hTf
    (Eventually.of_forall hF) hf hpA.nullMeasurableSet (measure_ne_top μ _)
  have hsum := hD.add hG
  rw [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro n
  refine (measure_symmDiff_le _ ((F n) ⁻¹' (P ⁻¹' {a})) _).trans ?_
  apply add_le_add_left
  have hset : (F n ⁻¹' (L n ⁻¹' {a})) ∆ (F n ⁻¹' (P ⁻¹' {a})) ⊆
      (F n) ⁻¹' {x | L n x ≠ P x} := by
    intro x hx
    by_contra hn
    have he : L n (F n x) = P (F n x) := by simpa using hn
    simp [mem_symmDiff,he] at hx
  exact (measure_mono hset).trans_eq
    ((hF n).measure_preimage (measurableSet_eq_fun (hm n) hp).compl.nullMeasurableSet)
theorem inter_symmDiff_measure_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    (A B C D : Set X) : μ ((A ∩ C) ∆ (B ∩ D)) ≤ μ (A ∆ B) + μ (C ∆ D) := by
  have h : (A ∩ C) ∆ (B ∩ D) ⊆ (A ∆ B) ∪ (C ∆ D) := by
    intro x hx
    simp only [mem_symmDiff,mem_inter_iff,mem_union] at *
    tauto
  exact (measure_mono h).trans (measure_union_le _ _)
theorem finite_cylinder_symmDiff_tendsto_zero {X J : Type} [MeasurableSpace X] {μ : Measure X}
    (S : Finset J) {E : ℕ → J → Set X} {D : J → Set X}
    (h : ∀ j ∈ S, Tendsto (fun n => μ (E n j ∆ D j)) atTop (𝓝 0)) :
    Tendsto (fun n => μ ((⋂ j ∈ S, E n j) ∆ (⋂ j ∈ S, D j))) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    simp only [Finset.set_biInter_insert]
    have ht := (h j (Finset.mem_insert_self j S)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))
    rw [add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) (fun n => inter_symmDiff_measure_le _ _ _ _)
theorem dynamic_cylinder_limit {X A J : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [R1Space X] [MeasurableSpace A] [MeasurableEq A] [MeasurableSingletonClass A]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {L : ℕ → X → A} {P : X → A} (hm : ∀ n, Measurable (L n)) (hp : Measurable P)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, L n x = P x)
    (S : Finset J) (a : J → A) {F : ℕ → J → C(X,X)} {f : J → C(X,X)}
    (hF : ∀ n j, j ∈ S → MeasurePreserving (F n j) μ μ)
    (hf : ∀ j ∈ S, MeasurePreserving (f j) μ μ)
    (hTf : ∀ j ∈ S, Tendsto (fun n => F n j) atTop (𝓝 (f j))) :
    Tendsto (fun n => μ ((⋂ j ∈ S, (F n j) ⁻¹' (L n ⁻¹' {a j})) ∆
                                      (⋂ j ∈ S, (f j) ⁻¹' (P ⁻¹' {a j})))) atTop (𝓝 0) := by
  apply finite_cylinder_symmDiff_tendsto_zero S
  exact fun j hj => moving_label_preimage hm hp h (fun n => hF n j hj) (hf j hj) (hTf j hj) (a j)
#print axioms dynamic_cylinder_limit
#print axioms finite_cylinder_symmDiff_tendsto_zero
#print axioms moving_label_preimage
#print axioms measure_disagreement_tendsto_zero
end ToralAbC.Nested.DualGauge.Native

