module
public import SKHighTempMarkedRing
public import SKR102MeshCells

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Set Finset ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {Γ β : ℝ}

/-- A β-normalized unit-clock L² probe. Cell coefficients are actual
Lebesgue integrals, never pointwise quadrature values. -/
def r102MeshRailTest (β : ℝ) (f : ClockVector) (k : ℕ) (p : History 1) : ℝ :=
  ∫ u,f u*r102MeshSpin β k p u ∂clock

def r102RingRailTest (β : ℝ) (f : ClockVector) (p : History 1) : ℝ :=
  ∫ u,f u*r102RingSpin β p u ∂clock

def r102GridRailTest (f : ClockVector) (k : ℕ) (i : Fin (k+1)) : ℝ :=
  ∫ u in r102GridCell k i,f u ∂clock

private theorem rail_mesh_integrand (β : ℝ) (f : ClockVector) (k : ℕ) :
    Measurable (fun z : History 1×ℝ=>f z.2*r102MeshSpin β k z.1 z.2) :=
  ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).mul (r102_mesh_spin_joint β k)

private theorem rail_ring_integrand (β : ℝ) (f : ClockVector) :
    Measurable (fun z : History 1×ℝ=>f z.2*r102RingSpin β z.1 z.2) :=
  ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).mul (r102_ring_spin_joint β)

theorem r102_mesh_railTest_meas (β : ℝ) (f : ClockVector) (k : ℕ) :
    Measurable (r102MeshRailTest β f k) :=
  (rail_mesh_integrand β f k).stronglyMeasurable.integral_prod_right.measurable

private theorem r102_mesh_railTest_integrable (β : ℝ) (f : ClockVector) (k : ℕ) (p : History 1) :
    Integrable (fun u=>f u*r102MeshSpin β k p u) clock := by
  refine ((Lp.memLp f).integrable (by norm_num)).abs.mono'
    (Measurable.of_uncurry_left (f:=fun p u=>f u*r102MeshSpin β k p u) (rail_mesh_integrand β f k)).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul,r102_mesh_spin_abs,mul_one]

private theorem r102_ring_railTest_integrable (β : ℝ) (f : ClockVector) (p : History 1) :
    Integrable (fun u=>f u*r102RingSpin β p u) clock := by
  refine ((Lp.memLp f).integrable (by norm_num)).abs.mono'
    (Measurable.of_uncurry_left (f:=fun p u=>f u*r102RingSpin β p u) (rail_ring_integrand β f)).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul]
  change |f u| *|spin p 0 (β*u)| ≤ |f u|
  rw [abs_spin,mul_one]

theorem r102_mesh_railTest_cap (β : ℝ) (f : ClockVector) (k : ℕ) (p : History 1) :
    |r102MeshRailTest β f k p| ≤ ∫ u,|f u| ∂clock := by
  refine (abs_integral_le_integral_abs ..).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [abs_mul,r102_mesh_spin_abs,mul_one]

theorem r102_ring_railTest_tame (β : ℝ) (f : ClockVector) : Tame (r102RingRailTest β f) := by
  refine ⟨(rail_ring_integrand β f).stronglyMeasurable.integral_prod_right.measurable,
    (∫ u,|f u| ∂clock),fun p=>?_⟩
  refine (abs_integral_le_integral_abs ..).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with u
  change |f u*spin p 0 (β*u)|=|f u|
  rw [abs_mul,abs_spin,mul_one]

theorem r102_mesh_railTest_limit (hb : 0≤β) (f : ClockVector) (p : History 1) :
    Tendsto (fun k=>r102MeshRailTest β f k p) atTop (𝓝 (r102RingRailTest β f p)) := by
  apply tendsto_integral_of_dominated_convergence (fun u=>|f u|)
  · exact fun k=>(r102_mesh_railTest_integrable β f k p).aestronglyMeasurable
  · exact ((Lp.memLp f).integrable (by norm_num)).abs
  · intro k
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_mul,r102_mesh_spin_abs,mul_one]
  · have hc : ∀ᵐ u ∂clock,u∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hc] with u hu
    exact (r102_mesh_spin_limit hb p (Ioc_subset_Icc_self hu)).const_mul _

theorem r102_mesh_railTest_grid (β : ℝ) (f : ClockVector) (k : ℕ) (p : History 1) :
    r102MeshRailTest β f k p = ∑ i,r102GridRailTest f k i*r102GridSpin β k p i := by
  unfold r102MeshRailTest
  rw [r102_grid_cell_sum k (r102_mesh_railTest_integrable β f k p)]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_congr_fun (r102_grid_cell_meas k i)
      (g:=fun u=>f u*r102GridSpin β k p i)
      (fun u hu=>by simp [r102MeshSpin,r102GridSpin,show roundTime k u=r102GridPin k i from hu]),
    integral_mul_const,r102GridRailTest]

theorem r102_ring_railTest_actual (hb : 0≤β) (f : ClockVector) (p : History 1) :
    r102RingRailTest β f p = inner ℝ f (spinVector (rail β p)) := by
  rw [MeasureTheory.L2.inner_def]
  have hc : ∀ᵐ u ∂clock,u∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  apply integral_congr_ae
  filter_upwards [hc,(spinRail_mem (rail β p)).coeFn_toLp] with u hu ht
  change f u*r102RingSpin β p u =
    inner ℝ (f u) ((spinRail_mem (rail β p)).toLp _ u)
  rw [ht]
  simp [spinRail,r102RingSpin,spin,unrollRail_rail hb p (Ioc_subset_Icc_self hu),mul_comm]

private theorem rail_expoZ_DCT {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ→Ω→ℝ} {g : Ω→ℝ} {B : ℝ}
    (hf : ∀ k,Measurable (f k)) (hB : ∀ k x,f k x≤B)
    (ht : ∀ x,Tendsto (fun k=>f k x) atTop (𝓝 (g x))) :
    Tendsto (fun k=>expoZ μ (f k)) atTop (𝓝 (expoZ μ g)) := by
  unfold expoZ
  apply tendsto_integral_of_dominated_convergence (fun _=>Real.exp B)
  · exact fun k=>(hf k).exp.aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact hB k x
  · exact Eventually.of_forall (fun x=>Real.continuous_exp.continuousAt.tendsto.comp (ht x))

def r102MeshRailMGF (Γ β : ℝ) (K : Kern) (f : ClockVector) (k : ℕ) : ℝ :=
  expoZ (freeLoops 1 Γ β) (fun p=>r102MeshMark β K k p+r102MeshRailTest β f k p) /
    expoZ (freeLoops 1 Γ β) (r102MeshMark β K k)

/-- Exact arbitrary signed L² field MGF transfer from the finite
pin grid to the literal continuum marked ring. The denominator is
kept correctly normalized, and K and f are fixed before the mesh limit. -/
theorem r102_arbitrary_mesh_MGF_limit (hg : 0≤Γ) (hb : 0<β) (K : Kern) (f : ClockVector) :
    Tendsto (r102MeshRailMGF Γ β K f) atTop
      (𝓝 (∫ x,Real.exp (inner ℝ f (spinVector x)) ∂markedSite Γ β K)) := by
  have := free_prob hg hb 1
  let μ := freeLoops 1 Γ β
  let V := localMark (n:=1) β K
  let Y := r102RingRailTest β f
  have HV : Tame V := local_tilt_tame _ _ _
  have hd := rail_expoZ_DCT (μ:=μ) (r102_mesh_mark_meas β K)
    (fun k p=>(le_abs_self _).trans (r102_mesh_mark_cap β K k p) )
    (r102_mesh_mark_limit hb.le K)
  have hn := rail_expoZ_DCT (μ:=μ)
    (fun k=>(r102_mesh_mark_meas β K k).add (r102_mesh_railTest_meas β f k))
    (fun k p=>add_le_add
      ((le_abs_self _).trans (r102_mesh_mark_cap β K k p))
      ((le_abs_self _).trans (r102_mesh_railTest_cap β f k p)))
    (fun p=>(r102_mesh_mark_limit hb.le K p).add (r102_mesh_railTest_limit hb.le f p))
  have hlim := Tendsto.div hn hd (expo_pos HV).ne'
  change Tendsto (r102MeshRailMGF Γ β K f) atTop (𝓝 (expoZ μ (fun p=>V p+Y p)/expoZ μ V)) at hlim
  suffices (∫ x,Real.exp (inner ℝ f (spinVector x)) ∂markedSite Γ β K) =
      expoZ μ (fun p=>V p+Y p)/expoZ μ V by simpa only [this] using hlim
  have hh : Measurable (fun x : Rail 1=>Real.exp (inner ℝ f (spinVector x))) :=
    ((measurable_pi_apply ()).comp (railFeature_meas (fun _ : Unit=>f))).exp
  rw [marked_site_is_ring hg hb K,integral_map (rail_m β).aemeasurable hh.aestronglyMeasurable]
  simp_rw [← r102_ring_railTest_actual hb.le]
  change (∫ p,Real.exp (Y p) ∂reweight μ V)=_
  rw [reweight_int HV]
  simp [expoZ,Real.exp_add]

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.r102_mesh_railTest_grid
#print axioms SK.ProjectedOverlap.r102_arbitrary_mesh_MGF_limit
