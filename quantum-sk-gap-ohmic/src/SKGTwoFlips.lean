module
public import SKGSampled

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

def plusSpin : Cube 1 := fun _ => false

def twoTape (u v : ℝ) : Tape 1 2 :=
  (show Fin 1 × ℝ × Fin 1 × ℝ × Unit from (0,u,0,v,()))

theorem two_tape_weight (hg : 0 < Γ) (hu : 0 < u) (huv : u < v) (hv : v < β) :
    closedWeight 0 Γ β plusSpin 2 (twoTape u v) ≠ 0 := by
  have h := huv.trans hv
  simp [closedWeight,finish,dyWeight,twoTape,hu,h,huv,hv,stay]
  positivity

theorem two_tape_mean (hb : 0 < β) (hu : 0 < u) (huv : u < v) (hv : v < β) :
    timeMean β 0 (record plusSpin 2 (twoTape u v)) = 1 - 2*(v/β-u/β) := by
  have f : (fun t => spin (record plusSpin 2 (twoTape u v)) 0 (β*t)) =
      (fun t => (1:ℝ) - 2 * (Set.Ico (u/β) (v/β)).indicator (1 : ℝ → ℝ) t) := by
    funext t
    have h (a : ℝ) : t < a/β ↔ β*t < a := by rw [lt_div_iff₀ hb,mul_comm]
    by_cases h1 : β*t < u
    · simp [spin,spinPath,record,twoTape,trajectory,pathAt,h1,Set.indicator,Set.mem_Ico,
          ← not_lt,h,SK.s,plusSpin]
    by_cases h2 : β*t < v
    · simp [spin,spinPath,record,twoTape,trajectory,pathAt,h1,h2,Set.indicator,Set.mem_Ico,
          ← not_lt,h,SK.s,plusSpin,Micro.flip]
      norm_num
    · simp [spin,spinPath,record,twoTape,trajectory,pathAt,h1,h2,Set.indicator,Set.mem_Ico,
          ← not_lt,h,SK.s,plusSpin]
  have k : Set.Ico (u/β) (v/β) ⊆ Set.Ioc 0 1 :=
    fun _ a => ⟨(div_pos hu hb).trans_le a.1,(a.2.trans (by rwa [div_lt_one hb])).le⟩
  have i : Integrable ((Set.Ico (u/β) (v/β)).indicator (1 : ℝ → ℝ)) clock :=
    (integrable_const _).indicator measurableSet_Ico
  rw [timeMean,f,integral_sub (integrable_const _) (i.const_mul _),integral_const_mul,
    integral_indicator_one measurableSet_Ico,integral_const,probReal_univ,one_smul]
  have r : clock.real (Set.Ico (u/β) (v/β)) = v/β-u/β := by
    rw [measureReal_def,clock,Measure.restrict_apply measurableSet_Ico,Set.inter_eq_self_of_subset_left k,
      ← measureReal_def,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr (div_le_div_of_nonneg_right huv.le hb.le))]
  rw [r]


theorem two_tape_ae (hg : 0 < Γ) (hb : 0 < β) {U : Set ℝ}
    (h : ∀ᵐ p ∂freeLoops 1 Γ β, timeMean β 0 p ∈ U) :
    ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ v ∂(volume : Measure ℝ),
      0 < u → u < v → v < β → 1 - 2*(v/β-u/β) ∈ U := by
  rw [freeLoops,gibbsLoops,ae_iff,Measure.smul_apply,smul_eq_mul,mul_eq_zero,
      or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (partition_pos ..))),
      ← ae_iff,loopMass,Measure.ae_sum_iff] at h
  have b := Measure.ae_sum_iff.mp (h plusSpin) 2
  have e := (ae_withDensity_iff (closed_meas 0 Γ β plusSpin 2)).mp
    (ae_of_ae_map (measurable_record plusSpin 2).aemeasurable b)
  simp only [baseTape] at e
  let V := (volume : Measure ℝ).restrict (Set.Ioo 0 β)
  change ∀ᵐ w : Fin 1 × ℝ × Fin 1 × ℝ × Unit ∂Measure.count.prod (V.prod (Measure.count.prod (V.prod (Measure.dirac ())))), closedWeight 0 Γ β plusSpin 2 w ≠ 0 → timeMean β 0 (record plusSpin 2 w) ∈ U at e
  have r := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod e) 0
  have k := (ae_restrict_iff' measurableSet_Ioo).mp (Measure.ae_ae_of_ae_prod r)
  filter_upwards [k] with u hu
  by_cases a : u ∈ Set.Ioo 0 β
  · have t := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (hu a)) 0
    have z := (ae_restrict_iff' measurableSet_Ioo).mp (Measure.ae_ae_of_ae_prod t)
    filter_upwards [z] with v hv
    intro h1 h2 h3
    have g := hv ⟨h1.trans h2,h3⟩
    rw [ae_dirac_eq] at g
    rw [← two_tape_mean hb h1 h2 h3]
    exact g (two_tape_weight hg h1 h2 h3)
  filter_upwards with v
  intro h1 h2 h3
  exact (a ⟨h1,h2.trans h3⟩).elim


theorem closed_of_volume_ae {U : Set ℝ} (h : IsClosed U)
    (e : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ U) (x : ℝ) : x ∈ U := by
  exact Measure.support_subset_of_isClosed h e (by rw [Measure.support_eq_univ];trivial : x ∈ (volume : Measure ℝ).support)

theorem two_tape_cover (hg : 0 < Γ) (hb : 0 < β) {U : Set ℝ} (c : IsClosed U)
    (h : ∀ᵐ p ∂freeLoops 1 Γ β, timeMean β 0 p ∈ U) : Set.Icc (-1:ℝ) 1 ⊆ U := by
  let P := fun u v : ℝ => 0 < u → u < v → v < β → 1 - 2*(v/β-u/β) ∈ U
  have e : ∀ᵐ u ∂(volume : Measure ℝ), ∀ v, P u v := by
    filter_upwards [two_tape_ae hg hb h] with u hu
    apply closed_of_volume_ae (U:={v | P u v}) _ hu
    exact isClosed_imp isOpen_const (isClosed_imp isOpen_Ioi
      (isClosed_imp isOpen_Iio (c.preimage (by fun_prop))))
  have a (u v : ℝ) : P u v := by
    apply closed_of_volume_ae (U:={t | P t v}) _ (e.mono fun t ht => ht v)
    exact isClosed_imp isOpen_Ioi (isClosed_imp isOpen_Iio
      (isClosed_imp isOpen_const (c.preimage (by fun_prop))))
  rw [← closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
  apply closure_minimal _ c
  rintro t ⟨ht,ht'⟩
  have g := a (β*(1+t)/4) (β*(3-t)/4) (by nlinarith) (by nlinarith) (by nlinarith)
  rwa [show 1-2*(β*(3-t)/4/β-β*(1+t)/4/β) = t by field_simp;ring] at g


theorem mean_full_support (hg : 0 < Γ) (hb : 0 < β) {μ : Measure (History 1)}
    (a : freeLoops 1 Γ β ≪ μ) :
    (μ.map (timeMean β 0)).support = Set.Icc (-1:ℝ) 1 := by
  apply Set.Subset.antisymm
  · refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    exact (ae_map_iff (mean_tame β 0).1.aemeasurable measurableSet_Icc).mpr
      (Eventually.of_forall fun p => abs_le.mp (mean_abs β 0 p))
  · apply two_tape_cover hg hb Measure.isClosed_support
    exact a.ae_le (ae_of_ae_map (mean_tame β 0).1.aemeasurable Measure.support_mem_ae)

theorem thermal_full_support (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (s y : ℝ) :
    ((thermalTilt Γ hb D s y).map (timeMean β 0)).support = Set.Icc (-1:ℝ) 1 := by
  apply mean_full_support hg hb
  have := free_prob hg.le hb 1
  rw [thermal_identification hg.le,conditionalSite,← tilt_reweight (spin_bounded ..)]
  exact absolutelyContinuous_tilted (tame_int (tame_exp (spin_bounded ..)))

-- REPORTS
end SK
end
end
#check SK.two_tape_weight
#print axioms SK.two_tape_weight
#check SK.two_tape_mean
#print axioms SK.two_tape_mean
#check SK.two_tape_ae
#print axioms SK.two_tape_ae
#check SK.closed_of_volume_ae
#print axioms SK.closed_of_volume_ae
#check SK.two_tape_cover
#print axioms SK.two_tape_cover
#check SK.mean_full_support
#print axioms SK.mean_full_support
#check SK.thermal_full_support
#print axioms SK.thermal_full_support
