import RR.Enumeration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Finset
open scoped Classical ENNReal
namespace RR.Transport
noncomputable section

theorem Positive.meas {U : Set Record} (p : Positive U) : MeasurableSet U := by
  have e : U = ⋃ d : Finset ℕ, {x : Record | (d : Set ℕ) ∈ U ∧ (d : Set ℕ) ⊆ x} := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨d,a,b⟩ := p _ h
      exact ⟨d,b _ (Set.Subset.refl _),a⟩
    exact fun ⟨_,h,s⟩ => p.up s h
  rw [e]
  apply MeasurableSet.iUnion
  intro d
  by_cases h : (d : Set ℕ) ∈ U
  · simp only [h,true_and,Set.subset_def,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_setOfPred.mpr (measurable_set_mem i)
  simp [h]

variable {I : Type} [Fintype I]

def outcome (F : I → Record → Record) (m j : ℕ) (x : I → Record) :=
  threshold m j (fun i => F i (x i))

theorem outcome_meas {F : I → Record → Record} (f : ∀ i, Enum.Operator (F i))
    (m j : ℕ) : Measurable (outcome F m j) := by
  apply measurable_set_iff.mpr
  intro k
  let b (x : I → Record) (i : I) := decide (k ∈ F i (x i))
  have d : Measurable b := by
    apply Measurable.of_eval
    intro i
    have r := ((f i).1 k).meas.preimage (measurable_pi_apply i (X:=fun _ => Record))
    apply measurable_to_countable'
    intro t
    change MeasurableSet {x : I → Record | decide (k ∈ F i (x i)) = t}
    cases t with
    | false => simp only [decide_eq_false_iff_not]; exact r.compl
    | true => simp only [decide_eq_true_eq]; exact r
  change Measurable (fun x : I → Record => 5*m+j < count (fun i => k ∈ F i (x i)))
  simpa only [Function.comp_def,b,decide_eq_true_eq] using
    (measurable_of_countable (fun v : I → Bool => 5*m+j < count (fun i => v i = true))).comp d

variable {μ ν : I → Measure Record} [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ν i)]

def replaceAt (i : I) (p : (I → Record) × Record) := Function.update p.1 i p.2

theorem resample (i : I) (same : ∀ k, k ≠ i → μ k = ν k) :
    MeasurePreserving (replaceAt i) ((Measure.pi μ).prod (ν i)) (Measure.pi ν) := by
  have m : Measurable (replaceAt i) := measurable_update'
  refine ⟨m,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  let t := Function.update s i Set.univ
  have e : replaceAt i ⁻¹' Set.univ.pi s = (Set.univ.pi t) ×ˢ s i := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage,replaceAt,Set.mem_prod,Set.mem_univ_pi]
    constructor
    · intro g
      refine ⟨fun k => ?_,by simpa using g i⟩
      by_cases h : k = i
      · simp [t,h]
      simpa [t,h] using g k
    rintro ⟨g,v⟩ k
    by_cases h : k = i
    · subst k; simpa using v
    simpa [t,h] using g k
  rw [e,Measure.prod_prod,Measure.pi_pi]
  conv_lhs => lhs; rw [← prod_erase_mul _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [t,Function.update_self,measure_univ,mul_one]
  congr 1
  apply prod_congr rfl
  intro k h
  have l := (mem_erase.mp h).1
  rw [same k l,Function.update_of_ne l]

theorem measure_slice {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (a : Measure X) (b : Measure Y) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {U : Set (X × Y)} (u : MeasurableSet U) :
    (a.prod b).real U = ∫ x, b.real (Prod.mk x ⁻¹' U) ∂a := by
  rw [Measure.real,Measure.prod_apply u]
  exact (integral_toReal (measurable_measure_prodMk_left u).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm

theorem slice_integrable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (a : Measure X) (b : Measure Y) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {U : Set (X × Y)} (u : MeasurableSet U) :
    Integrable (fun x => b.real (Prod.mk x ⁻¹' U)) a := by
  apply (integrable_const (1:ℝ)).mono'
    (measurable_measure_prodMk_left (ν:=b) u).ennreal_toReal.aestronglyMeasurable
  filter_upwards with x
  change ‖b.real (Prod.mk x ⁻¹' U)‖ ≤ (1:ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

end
end RR.Transport

namespace RR.Transport
open MeasureTheory Set Finset
open scoped Classical ENNReal
noncomputable section
variable {I : Type} [Fintype I]
variable {μ ν : I → Measure Record} [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ν i)]
variable {F : I → Record → Record} {U : Set Record}

def total (F : I → Record → Record) (m : ℕ) (μ : I → Measure Record) (U : Set Record) :=
  ∑ j ∈ range m, (Measure.pi μ).real (outcome F m j ⁻¹' U)

def outside (F : I → Record → Record) (i : I) (x : I → Record) (r : Record) (k : I) :=
  F k (Function.update x i r k)

omit [Fintype I] in
theorem outside_read (f : ∀ i, Enum.Operator (F i)) (i : I) (x : I → Record) :
    Readable (outside F i x) := by
  intro a k
  by_cases h : a = i
  · subst a
    simpa only [outside,Function.update_self] using (f i).1 k
  simp only [outside,Function.update_of_ne h]
  exact fun _ t => ⟨∅,by simp,fun _ _ => t⟩

def condTotal (F : I → Record → Record) (m : ℕ) (i : I) (σ : Measure Record)
    (U : Set Record) (x : I → Record) :=
  ∑ j ∈ range m, σ.real (event (outside F i x) m U j)

theorem total_eq (f : ∀ i, Enum.Operator (F i)) (m : ℕ) (p : Positive U) (i : I)
    (same : ∀ k, k ≠ i → μ k = ν k) :
    total F m ν U = ∫ x, condTotal F m i (ν i) U x ∂Measure.pi μ ∧
    Integrable (condTotal F m i (ν i) U) (Measure.pi μ) := by
  have t (j : ℕ) : MeasurableSet (replaceAt i ⁻¹' (outcome F m j ⁻¹' U)) :=
    (p.meas.preimage (outcome_meas f m j)).preimage (resample i same).measurable
  have a (j : ℕ) :
      Integrable (fun x => (ν i).real (event (outside F i x) m U j)) (Measure.pi μ) :=
    slice_integrable _ _ (t j)
  constructor
  · unfold total condTotal
    rw [integral_finsetSum (range m) (fun j _ => a j)]
    apply sum_congr rfl
    intro j _
    rw [← (resample i same).measureReal_preimage
      (p.meas.preimage (outcome_meas f m j)).nullMeasurableSet]
    exact measure_slice _ _ (t j)
  exact integrable_finsetSum _ fun j _ => a j

theorem one_law (f : ∀ i, Enum.Operator (F i)) (m : ℕ) (p : Positive U) (i : I)
    (same : ∀ k, k ≠ i → μ k = ν k) {δ : ℝ} (pos : 0 ≤ δ)
    (b : ∀ V, Positive V → |(μ i).real V - (ν i).real V| ≤ δ) :
    |total F m μ U - total F m ν U| ≤ δ := by
  obtain ⟨a,d⟩ := total_eq (μ:=μ) (ν:=μ) f m p i (fun _ _ => rfl)
  obtain ⟨c,e⟩ := total_eq f m p i same
  rw [a,c,← integral_sub d e]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (d.sub e).abs (integrable_const δ) ?_).trans (by simp))
  intro x
  exact shared_law m p i (fun r s k h => by simp [outside,h]) (outside_read f i x) pos b

def mix (μ ν : I → Measure Record) (A : Finset I) (i : I) := if i ∈ A then ν i else μ i

instance mix_prob (A : Finset I) (i : I) : IsProbabilityMeasure (mix μ ν A i) := by
  unfold mix
  split <;> infer_instance

theorem hybrid (f : ∀ i, Enum.Operator (F i)) (m : ℕ) (p : Positive U)
    {δ : I → ℝ} (pos : ∀ i, 0 ≤ δ i)
    (b : ∀ i V, Positive V → |(μ i).real V - (ν i).real V| ≤ δ i) (A : Finset I) :
    |total F m μ U - total F m (mix μ ν A) U| ≤ ∑ i ∈ A, δ i := by
  induction A using Finset.induction_on with
  | empty => simp [show mix μ ν ∅ = μ by funext i; simp [mix]]
  | @insert i A u h =>
    have t : |total F m (mix μ ν A) U - total F m (mix μ ν (insert i A)) U| ≤ δ i := by
      refine one_law f m p i (fun k v => ?_) (pos i) ?_
      · simp [mix,v]
      simpa [mix,u] using b i
    rw [sum_insert u,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add h t)

def probability (F : I → Record → Record) (m : ℕ) (μ : I → Measure Record) (U : Set Record) :=
  total F m μ U / (m:ℝ)

/-- Independent children. One uniform threshold per record, not per output integer. -/
theorem product_discrepancy (f : ∀ i, Enum.Operator (F i)) {m : ℕ} (hm : 0 < m)
    (p : Positive U) {δ : I → ℝ} (pos : ∀ i, 0 ≤ δ i)
    (b : ∀ i V, Positive V → |(μ i).real V - (ν i).real V| ≤ δ i) :
    |probability F m μ U - probability F m ν U| ≤ (∑ i, δ i) / (m:ℝ) := by
  have t := hybrid f m p pos b univ
  rw [show mix μ ν univ = ν by funext i; simp [mix]] at t
  rw [probability,probability,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  exact div_le_div_of_nonneg_right t (Nat.cast_pos.mpr hm).le
end
end RR.Transport
