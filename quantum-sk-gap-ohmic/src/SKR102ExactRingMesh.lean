module
public import SKContactCeiling

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

/-- The existing, right-rounded time mesh evaluated on the actual rail. -/
def r102MeshDyad (β : ℝ) (k : ℕ) (p : History n) (y : ℝ × ℝ) : ℝ :=
  overlap (rail β p (roundTime k y.1)) (rail β p (roundTime k y.2))

theorem r102_round_meas (k : ℕ) : Measurable (roundTime k) := by
  have m : Measurable (Int.ceil : ℝ → ℤ) := measurable_to_countable fun j => by
    simpa only [Int.preimage_ceil_singleton] using measurableSet_Ioc
  exact ((measurable_of_countable ((↑) : ℤ → ℝ)).comp
    (m.comp (measurable_id.mul measurable_const))).div_const _

set_option maxHeartbeats 600000 in
theorem r102_mesh_dyad_joint (β : ℝ) (k : ℕ) :
    Measurable (fun z : History n × (ℝ × ℝ) => r102MeshDyad β k z.1 z.2) := by
  have m : Measurable (fun t : ℝ => max 0 (min (roundTime k t) 1)) :=
    measurable_const.max ((r102_round_meas k).min measurable_const)
  let clamp := fun t : ℝ => max 0 (min (roundTime k t) 1)
  let f : History n × (ℝ × ℝ) → History n × (ℝ × ℝ) :=
    fun z => (z.1,clamp z.2.1,clamp z.2.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((m.comp measurable_snd.fst).prodMk (m.comp measurable_snd.snd))
  change Measurable ((fun z : History n × (ℝ × ℝ) => crossQ β z.1 z.1 z.2) ∘ f)
  exact (cross_joint n β).comp hf

theorem r102_mesh_dyad_cap (β : ℝ) (k : ℕ) (p : History n) (y : ℝ × ℝ) :
    |r102MeshDyad β k p y| ≤ 1 :=
  cross_cap β p p (max 0 (min (roundTime k y.1) 1), max 0 (min (roundTime k y.2) 1))

theorem r102_mesh_dyad_eventually (hb : 0 ≤ β) (p : History n) {y : ℝ × ℝ}
    (h1 : y.1 ∈ Icc (0:ℝ) 1) (h2 : y.2 ∈ Icc (0:ℝ) 1) :
    ∀ᶠ k in atTop, r102MeshDyad β k p y = crossQ β p p y := by
  filter_upwards [rail_stable hb p y.1,rail_stable hb p y.2] with k a b
  rw [r102MeshDyad,a,b]
  simp [rail,atUnit,crossQ,min_eq_left h1.2,max_eq_right h1.1,
    min_eq_left h2.2,max_eq_right h2.1]

/-- Integrate the mark on each cell. Point-sampling the L² field is not used. -/
def r102MeshMark (β : ℝ) (K : Kern) (k : ℕ) (p : History n) : ℝ :=
  (n:ℝ) * ∫ y, K y * r102MeshDyad β k p y ∂clock2

theorem r102_mesh_mark_meas (β : ℝ) (K : Kern) (k : ℕ) :
    Measurable (r102MeshMark (n:=n) β K k) := by
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (((Lp.stronglyMeasurable K).measurable.comp measurable_snd).mul
    (r102_mesh_dyad_joint β k)).stronglyMeasurable

theorem r102_mark_abs_int (K : Kern) : Integrable (fun y => |K y|) clock2 :=
  ((Lp.memLp K).integrable (by norm_num)).abs

theorem r102_mesh_mark_integrand_meas (β : ℝ) (K : Kern) (k : ℕ) (p : History n) :
    Measurable (fun y => K y * r102MeshDyad β k p y) :=
  (Lp.stronglyMeasurable K).measurable.mul
    (Measurable.of_uncurry_left (f := r102MeshDyad (n:=n) β k)
      (r102_mesh_dyad_joint β k))

theorem r102_mesh_mark_integrand_cap (β : ℝ) (K : Kern) (k : ℕ) (p : History n) (y : ℝ × ℝ) :
    ‖K y * r102MeshDyad β k p y‖ ≤ |K y| := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (r102_mesh_dyad_cap β k p y)

theorem r102_mesh_mark_cap (β : ℝ) (K : Kern) (k : ℕ) (p : History n) :
    |r102MeshMark β K k p| ≤ n * ∫ y, |K y| ∂clock2 := by
  rw [r102MeshMark,abs_mul,Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (r102_mark_abs_int K)
    (Eventually.of_forall (r102_mesh_mark_integrand_cap β K k p))

theorem r102_mesh_mark_limit (hb : 0 ≤ β) (K : Kern) (p : History n) :
    Tendsto (fun k => r102MeshMark β K k p) atTop (𝓝 (localMark β K p)) := by
  rw [localMark,test_repr]
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun y => |K y|)
  · exact fun k => (r102_mesh_mark_integrand_meas β K k p).aestronglyMeasurable
  · exact r102_mark_abs_int K
  · exact fun k => Eventually.of_forall (r102_mesh_mark_integrand_cap β K k p)
  · filter_upwards [ae_clock] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [r102_mesh_dyad_eventually hb p hy.1 hy.2] with k h
    rw [h]

theorem r102_mesh_Z_limit (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) :
    Tendsto (fun k => expoZ (freeLoops n Γ β) (r102MeshMark β K k)) atTop
      (𝓝 (expoZ (freeLoops n Γ β) (localMark β K))) := by
  have := free_prob hg hb n
  apply tendsto_integral_of_dominated_convergence
    (fun _ => Real.exp ((n:ℝ) * ∫ y, |K y| ∂clock2))
  · exact fun k => (r102_mesh_mark_meas β K k).exp.aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact (le_abs_self _).trans (r102_mesh_mark_cap β K k p)
  · exact Eventually.of_forall fun p =>
      Real.continuous_exp.continuousAt.tendsto.comp (r102_mesh_mark_limit hb.le K p)

/-- Actual normalized marked covariance converges at every fixed pair of
physical clock pins. The base measure at every mesh size is the very same
free quantum loop law, not a continuum interpolation hypothesis. -/
theorem r102_mesh_E_limit (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) {y : ℝ × ℝ}
    (h1 : y.1 ∈ Icc (0:ℝ) 1) (h2 : y.2 ∈ Icc (0:ℝ) 1) :
    Tendsto (fun k => expoE (freeLoops n Γ β) (r102MeshMark β K k)
      (fun p => r102MeshDyad β k p y)) atTop
      (𝓝 (expoE (freeLoops n Γ β) (localMark β K) (fun p => crossQ β p p y))) := by
  have := free_prob hg hb n
  unfold expoE
  refine Tendsto.div ?_ (r102_mesh_Z_limit hg hb K) (expo_pos (local_tilt_tame β K n)).ne'
  apply tendsto_integral_of_dominated_convergence
    (fun _ => Real.exp ((n:ℝ) * ∫ z, |K z| ∂clock2))
  · intro k
    exact ((r102_mesh_mark_meas β K k).exp.mul
      ((r102_mesh_dyad_joint β k).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (r102_mesh_dyad_cap β k p y)).trans
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (r102_mesh_mark_cap β K k p)))
  · refine Eventually.of_forall fun p =>
      (Real.continuous_exp.continuousAt.tendsto.comp (r102_mesh_mark_limit hb.le K p)).mul ?_
    exact tendsto_const_nhds.congr' ((r102_mesh_dyad_eventually hb.le p h1 h2).mono fun _ h => h.symm)

end SK
end
end
#print axioms SK.r102_round_meas
#print axioms SK.r102_mesh_dyad_joint
#print axioms SK.r102_mesh_dyad_cap
#print axioms SK.r102_mesh_dyad_eventually
#print axioms SK.r102_mesh_mark_meas
#print axioms SK.r102_mark_abs_int
#print axioms SK.r102_mesh_mark_integrand_meas
#print axioms SK.r102_mesh_mark_integrand_cap
#print axioms SK.r102_mesh_mark_cap
#print axioms SK.r102_mesh_mark_limit
#print axioms SK.r102_mesh_Z_limit
#print axioms SK.r102_mesh_E_limit
