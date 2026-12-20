module
public import SKRDeletedPanel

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
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {l : ℕ} {J : Sample n}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

theorem deleted_support_iff (a : atLastSite hg hb M ν ρ η) (r : Fin d ↪ ℕ) (w : Fin m → Fin d)
    {Y : Type} [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {G : MarkedPanel d → Y} (v : Continuous G) (z : Y) :
    z ∈ (ρ.toMeasure.map (G ∘ markedRead r w)).support ↔
    ∀ U ∈ 𝓝 z, MeasurableSet U → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ k in atTop, δ < deletedEvent Γ β (M k) w (G ⁻¹' U) := by
  let H := G ∘ markedRead r w
  have h : Continuous H := v.comp (marked_continuous r w)
  have l := a.2.1.1.2
  let μ := fun k => (cloneRetainedLaw hg hb 0 0 (lastSpin (M k))).toMeasure
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro s U e b
    obtain ⟨V,i,o,j⟩ := mem_nhds_iff.mp e
    have q := s V (o.mem_nhds j)
    rw [Measure.map_apply h.measurable o.measurableSet] at q
    obtain ⟨c,c₀,c₁⟩ := exists_between q
    have c₂ : c ≠ ⊤ := (c₁.trans_le le_top).ne
    have t := ProbabilityMeasure.le_liminf_measure_open_of_tendsto l (o.preimage h)
    refine ⟨c.toReal/Real.exp (rowBudget d β),div_pos
      (ENNReal.toReal_pos c₀.ne' c₂) (Real.exp_pos _),?_⟩
    filter_upwards [a.1.eventually (eventually_gt_atTop 0),eventually_lt_of_lt_liminf
      (c₁.trans_le t)] with k n₀ y
    have m : c < μ k (H ⁻¹' U) := y.trans_le (measure_mono (Set.preimage_mono i))
    rw [div_lt_iff₀ (Real.exp_pos _),mul_comm]
    exact ((ENNReal.toReal_lt_toReal c₂ (measure_ne_top _ _)).mpr m).trans_le
      (event_comparison hg hb n₀ r w (v.measurable b)).2
  intro s U e
  obtain ⟨V,i,o,j⟩ := exists_mem_nhds_isClosed_subset e
  obtain ⟨δ,b,f⟩ := s V i o.measurableSet
  apply lt_of_lt_of_le _ (measure_mono j)
  rw [Measure.map_apply h.measurable o.measurableSet]
  by_contra! g
  have t := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto l (o.preimage h)).trans g
  have u : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-rowBudget d β) * δ) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨k,n₀,x,y⟩ := ((a.1.eventually (eventually_gt_atTop 0)).and
    (f.and (eventually_lt_of_limsup_lt (t.trans_lt u)))).exists
  have p : (μ k (H ⁻¹' V)).toReal < Real.exp (-rowBudget d β)*δ :=
    ENNReal.toReal_lt_of_lt_ofReal y
  exact (not_lt_of_ge ((event_comparison hg hb n₀ r w (v.measurable o.measurableSet)).1.trans_lt
    p).le) (mul_lt_mul_of_pos_left x (Real.exp_pos _))

theorem deleted_empirical_fiber (a : atLastSite hg hb M ν ρ η) (w : Fin m → Fin d)
    (B : PinPanel d) (z : ↥Band) :
    z ∈ empiricalFiber ρ w B ↔
    ∀ U ∈ 𝓝 (B,z), MeasurableSet U → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ k in atTop, δ < deletedEvent Γ β (M k) w
        ((fun y : MarkedPanel d => (y.1,y.2.2)) ⁻¹' U) :=
  deleted_support_iff a (initialPins d) w
    (G:=fun y : MarkedPanel d => (y.1,y.2.2)) (by fun_prop) (B,z)

-- REPORTS
end SK
end
end
#check SK.deleted_support_iff
#print axioms SK.deleted_support_iff
#check SK.deleted_empirical_fiber
#print axioms SK.deleted_empirical_fiber
