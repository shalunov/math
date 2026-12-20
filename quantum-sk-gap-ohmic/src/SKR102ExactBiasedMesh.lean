module
public import SKR102MeshCurrentPassage

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ : ℝ}

/-- Bounded normalized exponential expectations, with no artificial
strictness or rate on the pointwise convergence premises. -/
theorem r102_normalized_expo_limit {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V f : ℕ → Ω → ℝ} {v g : Ω → ℝ} {B : ℝ}
    (mv : ∀ k, Measurable (V k)) (mf : ∀ k, Measurable (f k))
    (bv : ∀ k p, V k p ≤ B) (bf : ∀ k p, |f k p| ≤ 1)
    (vt : Tame v) (vl : ∀ p, Tendsto (fun k => V k p) atTop (𝓝 (v p)))
    (fl : ∀ p, Tendsto (fun k => f k p) atTop (𝓝 (g p))) :
    Tendsto (fun k => expoE μ (V k) (f k)) atTop (𝓝 (expoE μ v g)) := by
  have ex (p : Ω) : Tendsto (fun k => Real.exp (V k p)) atTop (𝓝 (Real.exp (v p))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (vl p)
  have d : Tendsto (fun k => expoZ μ (V k)) atTop (𝓝 (expoZ μ v)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp B)
    · exact fun k => (mv k).exp.aestronglyMeasurable
    · exact integrable_const _
    · intro k
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
      exact bv k p
    · exact Eventually.of_forall ex
  unfold expoE
  refine Tendsto.div ?_ d (expo_pos vt).ne'
  apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp B)
  · exact fun k => ((mv k).exp.mul (mf k)).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (bf k p)).trans
      (Real.exp_le_exp.mpr (bv k p))
  · exact Eventually.of_forall fun p => (ex p).mul (fl p)

def r102MeshSpin (β : ℝ) (k : ℕ) (p : History 1) (u : ℝ) : ℝ :=
  s (rail β p (roundTime k u)) 0

def r102RingSpin (β : ℝ) (p : History 1) (u : ℝ) : ℝ := spin p 0 (β*u)

theorem r102_mesh_spin_joint (β : ℝ) (k : ℕ) :
    Measurable (fun a : History 1 × ℝ => r102MeshSpin β k a.1 a.2) := by
  let clamp := fun t : ℝ => max 0 (min (roundTime k t) 1)
  have m : Measurable clamp :=
    measurable_const.max ((r102_round_meas k).min measurable_const)
  let f : History 1 × ℝ → History 1 × ℝ := fun a => (a.1,β*clamp a.2)
  have hf : Measurable f := measurable_fst.prodMk (measurable_const.mul (m.comp measurable_snd))
  change Measurable ((fun a : History 1 × ℝ => spin a.1 0 a.2) ∘ f)
  exact (spin_joint 1 0).comp hf

theorem r102_ring_spin_joint (β : ℝ) :
    Measurable (fun a : History 1 × ℝ => r102RingSpin β a.1 a.2) :=
  (spin_joint 1 0).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))

theorem r102_mesh_spin_abs (β : ℝ) (k : ℕ) (p : History 1) (u : ℝ) :
    |r102MeshSpin β k p u| = 1 := abs_spin p 0 (atUnit β (roundTime k u))

theorem r102_mesh_spin_limit (hb : 0 ≤ β) (p : History 1) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Tendsto (fun k => r102MeshSpin β k p u) atTop (𝓝 (r102RingSpin β p u)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [rail_stable hb p u] with k hp
  rw [r102MeshSpin,hp]
  simp [r102RingSpin,spin,rail,atUnit,min_eq_left hu.2,max_eq_right hu.1]

/-- A physical constant bias is integrated on ordinary time,
hence a single β on the normalized clock. -/
def r102MeshBias (β h : ℝ) (k : ℕ) (p : History 1) : ℝ :=
  (h*β) * ∫ u, r102MeshSpin β k p u ∂clock

def r102RingBias (β h : ℝ) (p : History 1) : ℝ :=
  (h*β) * ∫ u, r102RingSpin β p u ∂clock

theorem r102_mesh_bias_meas (β h : ℝ) (k : ℕ) : Measurable (r102MeshBias β h k) := by
  apply measurable_const.mul
  exact (r102_mesh_spin_joint β k).stronglyMeasurable.integral_prod_right.measurable

theorem r102_ring_bias_meas (β h : ℝ) : Measurable (r102RingBias β h) := by
  apply measurable_const.mul
  exact (r102_ring_spin_joint β).stronglyMeasurable.integral_prod_right.measurable

theorem r102_mesh_bias_cap (β h : ℝ) (k : ℕ) (p : History 1) :
    |r102MeshBias β h k p| ≤ |h*β| := by
  have q : ‖∫ u, r102MeshSpin β k p u ∂clock‖ ≤ 1 := by
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=clock) (f:=r102MeshSpin β k p)
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs,r102_mesh_spin_abs])
  rw [r102MeshBias,abs_mul,← Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) q

theorem r102_ring_bias_tame (β h : ℝ) : Tame (r102RingBias β h) := by
  refine ⟨r102_ring_bias_meas β h,|h*β|,fun p => ?_⟩
  have q : ‖∫ u, r102RingSpin β p u ∂clock‖ ≤ 1 := by
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=clock) (f:=r102RingSpin β p)
        (Eventually.of_forall fun u => by
          change ‖spin p 0 (β*u)‖ ≤ 1
          rw [Real.norm_eq_abs,abs_spin])
  rw [r102RingBias,abs_mul,← Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) q

theorem r102_mesh_bias_limit (hb : 0 ≤ β) (h : ℝ) (p : History 1) :
    Tendsto (fun k => r102MeshBias β h k p) atTop (𝓝 (r102RingBias β h p)) := by
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun k => (Measurable.of_uncurry_left (f:=r102MeshSpin β k)
      (r102_mesh_spin_joint β k)).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs,r102_mesh_spin_abs]
  · have hc : ∀ᵐ u ∂clock, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hc] with u hu
    exact r102_mesh_spin_limit hb p (Ioc_subset_Icc_self hu)

theorem r102_mesh_bias_congr_pins (β h : ℝ) {p q : History 1} (k : ℕ)
    (hpq : ∀ t ∈ r102Pins k, rail β p t = rail β q t) :
    r102MeshBias β h k p = r102MeshBias β h k q := by
  unfold r102MeshBias
  congr 1
  apply integral_congr_ae
  have hc : ∀ᵐ u ∂clock, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hc] with u hu
  unfold r102MeshSpin
  rw [hpq _ (r102_round_mem_pins k (Ioc_subset_Icc_self hu))]

def r102MeshTilt (β h : ℝ) (K : Kern) (k : ℕ) (p : History 1) : ℝ :=
  r102MeshMark β K k p + r102MeshBias β h k p

def r102RingTilt (β h : ℝ) (K : Kern) (p : History 1) : ℝ :=
  localMark β K p + r102RingBias β h p

theorem r102_mesh_tilt_meas (β h : ℝ) (K : Kern) (k : ℕ) :
    Measurable (r102MeshTilt β h K k) :=
  (r102_mesh_mark_meas β K k).add (r102_mesh_bias_meas β h k)

theorem r102_mesh_tilt_cap (β h : ℝ) (K : Kern) (k : ℕ) (p : History 1) :
    r102MeshTilt β h K k p ≤ (1:ℕ) * (∫ u, |K u| ∂clock2) + |h*β| :=
  add_le_add ((le_abs_self _).trans (r102_mesh_mark_cap β K k p))
    ((le_abs_self _).trans (r102_mesh_bias_cap β h k p))

theorem r102_mesh_tilt_limit (hb : 0 ≤ β) (h : ℝ) (K : Kern) (p : History 1) :
    Tendsto (fun k => r102MeshTilt β h K k p) atTop (𝓝 (r102RingTilt β h K p)) :=
  (r102_mesh_mark_limit hb K p).add (r102_mesh_bias_limit hb h p)

theorem r102_ring_tilt_tame (β h : ℝ) (K : Kern) : Tame (r102RingTilt β h K) :=
  tame_add (local_tilt_tame β K 1) (r102_ring_bias_tame β h)

/-- The connected response to the physical, fixed bias h. -/
def r102MeshConnected (Γ β h : ℝ) (K : Kern) (k : ℕ) (y : ℝ × ℝ) : ℝ :=
  let μ := freeLoops 1 Γ β
  let V := r102MeshTilt β h K k
  expoE μ V (fun p => r102MeshDyad β k p y) -
    expoE μ V (fun p => r102MeshSpin β k p y.1) * expoE μ V (fun p => r102MeshSpin β k p y.2)

def r102RingConnected (Γ β h : ℝ) (K : Kern) (y : ℝ × ℝ) : ℝ :=
  let μ := freeLoops 1 Γ β
  let V := r102RingTilt β h K
  expoE μ V (fun p => crossQ β p p y) -
    expoE μ V (fun p => r102RingSpin β p y.1) * expoE μ V (fun p => r102RingSpin β p y.2)

theorem r102_biased_mesh_connected_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : ℝ) (K : Kern) {y : ℝ × ℝ}
    (h1 : y.1 ∈ Icc (0:ℝ) 1) (h2 : y.2 ∈ Icc (0:ℝ) 1) :
    Tendsto (fun k => r102MeshConnected Γ β h K k y) atTop
      (𝓝 (r102RingConnected Γ β h K y)) := by
  have := free_prob hg hb 1
  have exp_limit {f : ℕ → History 1 → ℝ} {g : History 1 → ℝ}
      (mf : ∀ k, Measurable (f k)) (bf : ∀ k p, |f k p| ≤ 1)
      (lf : ∀ p, Tendsto (fun k => f k p) atTop (𝓝 (g p))) :=
    r102_normalized_expo_limit (μ := freeLoops 1 Γ β) (r102_mesh_tilt_meas β h K) mf
      (r102_mesh_tilt_cap β h K) bf (r102_ring_tilt_tame β h K)
      (r102_mesh_tilt_limit hb.le h K) lf
  have s {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :=
    exp_limit (f := fun k p => r102MeshSpin β k p u)
      (fun k => Measurable.of_uncurry_right (f:=r102MeshSpin β k) (y:=u)
        (r102_mesh_spin_joint β k))
      (fun k p => (r102_mesh_spin_abs β k p u).le)
      (fun p => r102_mesh_spin_limit hb.le p hu)
  have d := exp_limit (f := fun k p => r102MeshDyad β k p y)
    (fun k => Measurable.of_uncurry_right (f:=r102MeshDyad (n:=1) β k) (y:=y)
      (r102_mesh_dyad_joint β k))
    (fun k p => r102_mesh_dyad_cap β k p y)
    (fun p => tendsto_const_nhds.congr' ((r102_mesh_dyad_eventually hb.le p h1 h2).mono
      fun _ he => he.symm))
  exact d.sub ((s h1).mul (s h2))

end SK
end
end
#print axioms SK.r102_normalized_expo_limit
#print axioms SK.r102_mesh_spin_joint
#print axioms SK.r102_ring_spin_joint
#print axioms SK.r102_mesh_spin_abs
#print axioms SK.r102_mesh_spin_limit
#print axioms SK.r102_mesh_bias_meas
#print axioms SK.r102_ring_bias_meas
#print axioms SK.r102_mesh_bias_cap
#print axioms SK.r102_ring_bias_tame
#print axioms SK.r102_mesh_bias_limit
#print axioms SK.r102_mesh_bias_congr_pins
#print axioms SK.r102_mesh_tilt_meas
#print axioms SK.r102_mesh_tilt_cap
#print axioms SK.r102_mesh_tilt_limit
#print axioms SK.r102_ring_tilt_tame
#print axioms SK.r102_biased_mesh_connected_limit
