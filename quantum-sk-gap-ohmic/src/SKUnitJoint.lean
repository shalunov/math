module
public import SKVolumeTouch

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}

def roundTime (k : ℕ) (t : ℝ) : ℝ := (⌈t*((k:ℝ)+1)⌉ : ℤ) / ((k:ℝ)+1)

theorem round_right (t : ℝ) : Tendsto (fun k => roundTime k t) atTop (𝓝[≥] t) := by
  have a (k) : t ≤ roundTime k t :=
    (le_div_iff₀ (by positivity)).mpr (Int.le_ceil _)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall a⟩
  have b := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
  rw [add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b a fun k => ?_
  unfold roundTime
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact (Int.ceil_lt_add_one _).le

theorem spin_joint (n : ℕ) (i : Fin n) :
    Measurable (fun z : History n × ℝ => spin z.1 i z.2) := by
  have m : Measurable (Int.ceil : ℝ → ℤ) := measurable_to_countable fun k => by
    simpa only [Int.preimage_ceil_singleton] using measurableSet_Ioc
  have r (k : ℕ) : Measurable (fun z : History n × ℝ => spin z.1 i (roundTime k z.2)) := by
    have u : Measurable (fun y : ℤ × History n => spin y.2 i (y.1 / ((k:ℝ)+1))) :=
      measurable_from_prod_countable_right (α := ℤ) (β := History n) fun j => spin_m i ((j:ℝ) / (k+1:ℝ))
    exact u.comp (((m.comp (measurable_snd.mul measurable_const))).prodMk measurable_fst)
  apply measurable_of_tendsto_metrizable r
  apply tendsto_pi_nhds.mpr
  rintro ⟨p,t⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [(round_right t).eventually (path_right p.start p.count p.tape t)] with k hk
  exact congrArg (fun x => SK.s x i) hk.symm

theorem cross_joint (n : ℕ) (β : ℝ) :
    Measurable (fun a : History n × (ℝ × ℝ) => crossQ β a.1 a.1 a.2) := by
  unfold crossQ overlap
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  exact ((spin_joint n i).comp (measurable_fst.prodMk
    (measurable_const.mul measurable_snd.fst))).mul
      ((spin_joint n i).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd.snd)))

theorem unit_joint (Γ : ℝ) (hb : 0 < β) :
    Measurable (fun a : GridSpace β × (ℝ × ℝ) => unitProfile Γ hb a.1 a.2) := by
  unfold unitProfile limitQ profile
  apply Measurable.iInf
  intro i
  exact (((read_cont (origin hb) i).measurable.comp measurable_fst).add (by fun_prop))

theorem ae_clock : ∀ᵐ y ∂clock2, y.1 ∈ Icc (0:ℝ) 1 ∧ y.2 ∈ Icc (0:ℝ) 1 := by
  unfold clock2 clock
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun _ h =>
    ⟨Ioc_subset_Icc_self h.1,Ioc_subset_Icc_self h.2⟩

theorem clock_duration (hb : 0 < β) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : β*x ∈ Icc 0 β :=
  ⟨mul_nonneg hb.le h.1,mul_le_of_le_one_right hb.le h.2⟩

theorem time_gap {x y : ℝ} (hx : x ∈ Icc 0 β) (hy : y ∈ Icc 0 β) :
    |x-y| ∈ Icc 0 β :=
  ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩⟩

theorem unit_bound (hg : 0 ≤ Γ) {z : GridSpace β} (hz : GridGood Γ hb z) :
    ∀ᵐ y ∂clock2, |unitProfile Γ hb z y| ≤ 1 :=
  ae_clock.mono fun _ h => abs_le.mpr (profile_bound hg hz
    (time_gap (clock_duration hb h.1) (clock_duration hb h.2)))

-- REPORTS
end SK
end
end
#check SK.round_right
#print axioms SK.round_right
#check SK.spin_joint
#print axioms SK.spin_joint
#check SK.cross_joint
#print axioms SK.cross_joint
#check SK.unit_joint
#print axioms SK.unit_joint
#check SK.ae_clock
#print axioms SK.ae_clock
#check SK.clock_duration
#print axioms SK.clock_duration
#check SK.time_gap
#print axioms SK.time_gap
#check SK.unit_bound
#print axioms SK.unit_bound
