module
public import SKMeshRecursion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

variable {a₁ a₂ a₃ : Fin m} {hb : 0 < β}

theorem every_pair_support (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (t : i ≠ j) : x (i,j) ∈ (overlapMarginal ρ).support := by
  have w : ∀ᵐ y ∂ρ.toMeasure, y (i,j) ∈ (overlapMarginal ρ).support := by
    rw [ae_iff,← measureReal_eq_zero_iff]
    have g := edge_marginal s t (B:=(overlapMarginal ρ).supportᶜ)
      Measure.isClosed_support.measurableSet.compl
    refine g.trans ((measureReal_eq_zero_iff).mpr ?_)
    exact ae_iff.mp Measure.support_mem_ae
  exact Measure.support_subset_of_isClosed
    (Measure.isClosed_support.preimage (continuous_apply (i,j))) w hx

theorem static_rank_one (hb : 0 < β) :
    ∃ u : ClockVector, clockRank u u = probeMark hb 0 ∧ (∫ t, u t ∂clock) = 1 := by
  have v := memLp_const (p:=2) (μ:=clock) (1:ℝ)
  let u := v.toLp _
  refine ⟨u,?_,(integral_congr_ae v.coeFn_toLp).trans (by simp)⟩
  apply Lp.ext
  filter_upwards [(separated_mem u u).coeFn_toLp,(osc_mem hb 0).coeFn_toLp,
    Measure.quasiMeasurePreserving_fst.ae v.coeFn_toLp,
    Measure.quasiMeasurePreserving_snd.ae v.coeFn_toLp] with t h g i j
  change u t.1 = 1 at i
  change u t.2 = 1 at j
  simp only [clockRank,probeMark,h,g,separableTest,i,j,mul_one,oscillator,abs_zero,thermal_zero]

theorem static_length (hb : 0 < β) : ‖probeMark hb 0‖^2 = 1 := by
  obtain ⟨u,r,s⟩ := static_rank_one hb
  have f := static_projector hb u u
  rwa [r,s,mul_one,real_inner_self_eq_norm_sq] at f

theorem top_le_norm (a : AdmissibleTop hb D α z) : z.val ≤ ‖D‖ := by
  obtain ⟨u,b,_⟩ := static_rank_one hb
  have l := a.2.2.2 u
  rw [b,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,static_length,mul_one,
    sub_nonneg] at l
  exact l.trans ((le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) (probe_cap hb 0))))

theorem rounded_top_clock (a : AdmissibleTop hb D α z) (k : ℕ) :
    positiveClock (D - (rounded k z).val • probeMark hb 0) := by
  have t := (mesh_error k (a.2.1 z a.1).1).1
  constructor
  · intro u v
    have h := a.2.2.1 u v
    simp only [inner_sub_right,real_inner_smul_right,static_projector,
      mul_comm (∫ t, v t ∂clock) (∫ t, u t ∂clock)] at h ⊢
    linarith
  intro u
  have h := a.2.2.2 u
  simp only [inner_sub_right,real_inner_smul_right,static_projector,sub_nonneg] at h ⊢
  exact (mul_le_mul_of_nonneg_right t (mul_self_nonneg _)).trans h

-- REPORTS
end SK
end
end
#check SK.every_pair_support
#print axioms SK.every_pair_support
#check SK.static_rank_one
#print axioms SK.static_rank_one
#check SK.static_length
#print axioms SK.static_length
#check SK.top_le_norm
#print axioms SK.top_le_norm
#check SK.rounded_top_clock
#print axioms SK.rounded_top_clock
