module
public import SKFilteredSelection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable (E : ℕ → ℕ → (ℕ → ℝ) → ℝ)
  (hi : ∀ j n, Integrable (E j n) boxLaw)
  (hnn : ∀ j n, 0 ≤ᵐ[boxLaw] E j n)
  (hm : ∀ j, Tendsto (fun n => ∫ a, E j n a ∂boxLaw) atTop (𝓝 0))

include hi hnn hm in
theorem restricted_errors (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (X : Kern) (s : Finset ℕ) {e : ℝ} (p : 0 < e) :
    ∃ᶠ n in atTop, 0 < n ∧ ∃ a, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) ∧
      tensorGain n Γ β γ X a < physicalF Γ β X + e ∧ ∀ j ∈ s, E j n a < e := by
  let B := fun j n => {a | e ≤ E j n a}
  let S := fun n => ⋃ j ∈ s, B j n
  have q (j) : Tendsto (fun n => boxLaw.real (B j n)) atTop (𝓝 0) := by
    have w := (hm j).div_const e
    rw [zero_div] at w
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => (le_div_iff₀ p).mpr ?_) w
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (hnn j n) (hi j n) e
  have y : Tendsto (fun n => boxLaw.real (S n)) atTop (𝓝 0) := by
    have r := tendsto_finsetSum s (fun j _ => q j)
    simp only [sum_const_zero] at r
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_biUnion_finset_le ..) r
  apply (frequent_restricted hg hb h X p S y).mono
  rintro n ⟨hn,a,ha,t,v⟩
  refine ⟨hn,a,ha,v,fun j hj => lt_of_not_ge fun l => t ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨j,hj,l⟩

include hi hnn hm in
theorem select_countably (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (X : Kern) :
    ∃ (N : ℕ → ℕ) (u : ℕ → ℕ → ℝ), Tendsto N atTop atTop ∧
      (∀ k, 0 < N k ∧ (∀ j, u k j ∈ Set.Icc (1:ℝ) 2) ∧
        tensorGain (N k) Γ β γ X (u k) < physicalF Γ β X + 1/((k:ℝ)+1)) ∧
      ∀ j, ∀ᶠ k in atTop, E j (N k) (u k) < 1/((k:ℝ)+1) := by
  have f (k : ℕ) := (((restricted_errors E hi hnn hm hg hb h X (Finset.range k)
    (show 0 < 1/((k:ℝ)+1) by positivity))).and_eventually (eventually_ge_atTop k)).exists
  choose N t using f
  choose u w using fun k => (t k).1.2
  refine ⟨N,u,tendsto_atTop_mono (fun k => (t k).2) tendsto_id,
    fun k => ⟨(t k).1.1,(w k).1,(w k).2.1⟩,?_⟩
  intro j
  filter_upwards [eventually_gt_atTop j] with k r
  exact (w k).2.2 j (mem_range.mpr r)

-- REPORTS
end SK
end
end
#check SK.restricted_errors
#print axioms SK.restricted_errors
#check SK.select_countably
#print axioms SK.select_countably
