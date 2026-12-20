module
public import SKGTails

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}

def suffixDeficit (β : ℝ) (α : Measure ↥Band) (s : ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.Ico (clockIndex k s) (k+1), (1 - slabMass α k i) * width β k ^ 2

theorem suffix_deficit_bound {α : Measure ↥Band} [IsProbabilityMeasure α]
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hst : s ≤ t) (β : ℝ) (k : ℕ) :
    α.real {y | t < y.val} * β^2 * (level k (clockIndex k t) - s) ≤
      suffixDeficit β α s k := by
  let c := α.real {y | t < y.val}
  let i := clockIndex k s
  let j := clockIndex k t
  have ij : i ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity : (0:ℝ) ≤ (k:ℝ)+1))
  have mass : 0 ≤ c := measureReal_nonneg
  calc
    _ ≤ c * β^2 * (level k j - level k i) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (left_index k hs).2.1 _) (by positivity)
    _ = ∑ l ∈ Finset.Ico i j, c * width β k ^ 2 := by
      rw [Finset.sum_const,Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub ij]
      unfold level width
      rw [div_pow,Real.sq_sqrt (by positivity)]
      ring
    _ ≤ ∑ l ∈ Finset.Ico i j, (1 - slabMass α k l) * width β k ^ 2 := by
      apply Finset.sum_le_sum
      intro l hl
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h : level k (l+1) ≤ t :=
        (level_mono k (Finset.mem_Ico.mp hl).2).trans (left_index k ht).2.1
      have v : {y : ↥Band | t < y.val} ⊆ {y : ↥Band | y.val < level k (l+1)}ᶜ :=
        fun _ hy => not_lt_of_ge (h.trans (le_of_lt hy))
      have u := measureReal_mono (μ:=α) v
      rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_subtype_coe measurable_const)] at u
      exact u
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Ico_subset_Ico_right (left_index k ht).1
      intro l _ _
      exact mul_nonneg (sub_nonneg.mpr (slab_unit (α:=α) k l).2) (sq_nonneg _)

theorem suffix_deficit_positive {α : Measure ↥Band} [IsProbabilityMeasure α]
    {z : ↥Band} (hb : 0 < β) (e : z ∈ α.support) (hs : 0 ≤ s) (r : s < z.val) :
    ∃ δ > 0, ∀ᶠ k in atTop, δ ≤ suffixDeficit β α s k := by
  obtain ⟨t,st,tz⟩ := exists_between r
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨hs.trans st.le,tz.le.trans z.property.2⟩
  have b := (Measure.mem_support_iff_forall z).mp e {y | t < y.val}
    ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds tz)
  have c : 0 < α.real {y | t < y.val} := ENNReal.toReal_pos b.ne' (measure_ne_top _ _)
  obtain ⟨u,su,ut⟩ := exists_between st
  refine ⟨α.real {y | t < y.val} * β^2 * (u-s),by have := sub_pos.mpr su; positivity,?_⟩
  have a := tracks_floor (r:=fun _ => t) (fun _ => ht) tendsto_const_nhds
  filter_upwards [a.2.eventually (lt_mem_nhds ut)] with k hk
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (le_of_lt hk) _)
    (mul_nonneg c.le (sq_nonneg _))).trans
      (suffix_deficit_bound ⟨hs,r.le.trans z.property.2⟩ ht st.le β k)

-- REPORTS
end SK
end
end
#check SK.suffix_deficit_bound
#print axioms SK.suffix_deficit_bound
#check SK.suffix_deficit_positive
#print axioms SK.suffix_deficit_positive
