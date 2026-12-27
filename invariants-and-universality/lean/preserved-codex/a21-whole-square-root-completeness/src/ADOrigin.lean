import ADPrefixes

/-! On almost every orbit, for every desired accuracy, one finite window
suffices at once for all lengths and both time directions. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift

variable {A : Type}

def mistakes (S : Tape A → Tape A) (f : Tape A → A) (a : ℝ)
    (x : Tape A) (C : Code A) :=
  ∀ n : ℕ, ∑ i ∈ Finset.range n,
    {z | C.run z ≠ f z}.indicator (fun _ => (1:ℝ)) (S^[i] x) ≤ n*a

def good (f : Tape A → A) (a : ℝ) (x : Tape A) :=
  ∃ C : Code A, mistakes step f a x C ∧ mistakes back f a x C

variable [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {μ : Measure (Tape A)} [IsProbabilityMeasure μ]

theorem ae_good (hS : MeasurePreserving step μ μ) {f : Tape A → A} (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) : ∀ᵐ x ∂μ, good f a x := by
  rw [ae_iff]
  let D := {x | ¬ good f a x}
  change μ D = 0
  by_contra hn
  have hd : 0 < (μ D).toReal := ENNReal.toReal_pos hn (measure_ne_top μ D)
  let b := (μ D).toReal / 4
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨C,hC⟩ := approximate μ f hf (mul_pos hb ha)
  let F := {z | C.run z ≠ f z}
  have hF : MeasurableSet F := (measurableSet_eq_fun C.measurable_run hf).compl
  have h₁ := exceptional_small hS hF ha hC
  have h₂ := exceptional_small (back_preserves hS) hF ha hC
  have hs : D ⊆ exceptional step F a ∪ exceptional back F a := by
    intro x hx
    by_contra hh
    exact hx ⟨C,prefix_budget (fun h => hh (Or.inl h)),prefix_budget (fun h => hh (Or.inr h))⟩
  have he := (measure_mono (μ:=μ) hs).trans
    ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  rw [← ENNReal.ofReal_add hb.le hb.le] at he
  have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (add_nonneg hb.le hb.le)] at hv
  unfold b at hv
  linarith

theorem ae_each (hS : MeasurePreserving step μ μ) {f : Tape A → A} (hf : Measurable f) :
    ∀ᵐ x ∂μ, ∀ a : ℝ, 0 < a → good f a x := by
  have h : ∀ᵐ x ∂μ, ∀ m : ℕ, good f (1 / ((m:ℝ)+1)) x :=
    ae_all_iff.mpr fun _ => ae_good hS hf (by positivity)
  filter_upwards [h] with x hx
  intro a ha
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt ha
  obtain ⟨C,hfwd,hbwd⟩ := hx m
  exact ⟨C,fun n => (hfwd n).trans (mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg _)),
    fun n => (hbwd n).trans (mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg _))⟩

end ToralAbC.Nested.Descent.Shift
