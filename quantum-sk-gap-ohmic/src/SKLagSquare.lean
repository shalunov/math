module
public import SKLagTransfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
variable {ι : Type} {X : Type} [TopologicalSpace X] {v : ∀ n, Ω n → SpectrumP}
variable [∀ n, IsProbabilityMeasure (P n)]

def lagSquare (β : ℝ) (c f : ℝ → ℝ) := ∫ t in Ioo 0 β, (f t-c t)^2

theorem compact_lag_le (hb : 0 < β) (q : CompactP) (ht : t ∈ Ioo 0 β) :
    ‖compactLag β q t‖ ≤ 2 := by
  simpa only [compactLag,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := (q : Measure CompactX))
      (Eventually.of_forall (testK_bound (Ioo_subset_Icc_self (lag_fraction hb ht))))

theorem square_bound (hb : 0 < β) (hc : NormalLag β c) :
    ∃ B : ℝ, ∀ q : CompactP,
      AEStronglyMeasurable (fun t => (compactLag β q t-c t)^2) (volume.restrict (Ioo 0 β)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 β), ‖(compactLag β q t-c t)^2‖ ≤ B := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.cont
  refine ⟨(2+M)^2,fun q => ⟨(((lag_time_cont hb q).sub
    (hc.cont.mono Ioo_subset_Icc_self)).pow 2).aestronglyMeasurable measurableSet_Ioo,?_⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
    (compact_lag_le hb q ht) (hM _ (Ioo_subset_Icc_self ht)))) _

theorem square_cont (hb : 0 < β) (hc : NormalLag β c) :
    Continuous (fun q : CompactP => lagSquare β c (compactLag β q)) := by
  obtain ⟨B,hB⟩ := square_bound hb hc
  apply continuous_iff_continuousAt.mpr
  intro q
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun p => (hB p).1) (Eventually.of_forall fun p => (hB p).2)
      (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (((lag_test_cont hb ht).tendsto q).sub_const (c t)).pow 2

theorem match_square (hb : 0 < β) (hc : NormalLag β c)
    (h : lagSquare β c (compactLag β ρ) = 0) : LagMatch β c ρ := by
  obtain ⟨B,hB⟩ := square_bound hb hc
  have a := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun t =>
    sq_nonneg (compactLag β ρ t-c t)) ((integrable_const B).mono' (hB ρ).1 (hB ρ).2)).mp h
  have b : compactLag β ρ =ᵐ[volume.restrict (Ioo 0 β)] c := by
    filter_upwards [a] with t ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  exact fun _ ht => Measure.eqOn_of_ae_eq b (lag_time_cont hb ρ)
    (hc.cont.mono Ioo_subset_Icc_self) (by rw [isOpen_Ioo.interior_eq];exact subset_closure) ht

theorem square_in_probability (hb : 0 < β) (hc : NormalLag β c)
    (hv : ∀ n w, NonnegFreq (v n w))
    (h : NearReal P (fun n w => lagSquare β c (thermalLag β (v n w))) 0) :
    ∃ ν, SpectralLimit β c ν ∧ WeakInProb P v ν := by
  refine pass_menu hb hc hv (f := fun _ : Unit => fun q => lagSquare β c (compactLag β q))
    (b := fun _ => 0) (fun _ => square_cont hb hc) (fun _ => ?_)
    (fun _ e => match_square hb hc (e ()))
  simp_rw [show ∀ n w, compactLag β (compactify β (v n w)) = thermalLag β (v n w) from
    fun n w => funext (compact_test hb (hv n w))]
  exact h

theorem square_lag_limit (hb : 0 < β) (hc : NormalLag β c)
    {u : ℕ → SpectrumP} (hu : ∀ n, NonnegFreq (u n))
    (h : Tendsto (fun n => lagSquare β c (thermalLag β (u n))) atTop (𝓝 0)) :
    ∃ ν, SpectralLimit β c ν ∧ Tendsto u atTop (𝓝 ν) := by
  obtain ⟨m,a,b⟩ := square_in_probability (v := fun n (_ : Unit) => u n)
    hb hc (fun n _ => hu n) (point_real h)
  exact ⟨m,a,point_weak b⟩

-- REPORTS
end SK
end
end
#check SK.compact_lag_le
#print axioms SK.compact_lag_le
#check SK.square_bound
#print axioms SK.square_bound
#check SK.square_cont
#print axioms SK.square_cont
#check SK.match_square
#print axioms SK.match_square
#check SK.square_in_probability
#print axioms SK.square_in_probability
#check SK.square_lag_limit
#print axioms SK.square_lag_limit
