module
public import SKR102ExactRingMesh

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

/-- Equally spaced pins of the very same quantum loop measure. -/
def r102Pins (k : ℕ) : Finset ℝ :=
  (Finset.range (k+2)).image (fun j : ℕ => (j:ℝ)/((k:ℝ)+1))

theorem r102_round_mem_pins (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    roundTime k t ∈ r102Pins k := by
  let z : ℤ := ⌈t*((k:ℝ)+1)⌉
  have hz0 : 0 ≤ z := Int.ceil_nonneg (mul_nonneg ht.1 (by positivity))
  have hz1 : z ≤ (k:ℤ)+1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact mul_le_of_le_one_left (by positivity) ht.2
  have hz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  have hn : z.toNat < k+2 := by omega
  apply Finset.mem_image.mpr
  refine ⟨z.toNat,Finset.mem_range.mpr hn,?_⟩
  unfold roundTime
  congr 1
  exact_mod_cast (show (z.toNat : ℤ) = ⌈t*((k:ℝ)+1)⌉ from hz)

theorem r102_mesh_dyad_congr_pins {p q : History n} (k : ℕ) {y : ℝ × ℝ}
    (h1 : y.1 ∈ Icc (0:ℝ) 1) (h2 : y.2 ∈ Icc (0:ℝ) 1)
    (hpq : ∀ t ∈ r102Pins k, rail β p t = rail β q t) :
    r102MeshDyad β k p y = r102MeshDyad β k q y := by
  unfold r102MeshDyad
  rw [hpq _ (r102_round_mem_pins k h1),hpq _ (r102_round_mem_pins k h2)]

/-- The action, not merely the displayed observable, depends only on the
true finite pin projection (with the field integrated over each cell). -/
theorem r102_mesh_mark_congr_pins (K : Kern) {p q : History n} (k : ℕ)
    (hpq : ∀ t ∈ r102Pins k, rail β p t = rail β q t) :
    r102MeshMark β K k p = r102MeshMark β K k q := by
  unfold r102MeshMark
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_clock] with y hy
  rw [r102_mesh_dyad_congr_pins k hy.1 hy.2 hpq]

def r102MeshCov (Γ β : ℝ) (K : Kern) (k : ℕ) (y : ℝ × ℝ) : ℝ :=
  expoE (freeLoops 1 Γ β) (r102MeshMark β K k) (fun p => r102MeshDyad β k p y)

def r102RingCov (Γ β : ℝ) (K : Kern) (y : ℝ × ℝ) : ℝ :=
  expoE (freeLoops 1 Γ β) (localMark β K) (fun p => crossQ β p p y)

theorem r102_mesh_cov_meas (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (k : ℕ) :
    Measurable (r102MeshCov Γ β K k) := by
  have := free_prob hg hb 1
  unfold r102MeshCov expoE
  apply Measurable.div_const
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_left
  exact (((r102_mesh_mark_meas β K k).comp measurable_fst).exp.mul
    (r102_mesh_dyad_joint (n:=1) β k)).stronglyMeasurable

theorem r102_ring_cov_meas (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) :
    Measurable (r102RingCov Γ β K) := by
  have := free_prob hg hb 1
  unfold r102RingCov expoE
  apply Measurable.div_const
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_left
  exact (((local_tilt_tame β K 1).1.comp measurable_fst).exp.mul
    (cross_joint 1 β)).stronglyMeasurable

set_option maxHeartbeats 600000 in
theorem r102_mesh_cov_cap (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (k : ℕ) (y : ℝ × ℝ) :
    |r102MeshCov Γ β K k y| ≤ 1 := by
  have := free_prob hg hb 1
  apply expo_bound
  · exact ⟨r102_mesh_mark_meas β K k,_,r102_mesh_mark_cap β K k⟩
  · have hm := Measurable.of_uncurry_right (f := r102MeshDyad (n:=1) β k) (y := y)
      (r102_mesh_dyad_joint (n:=1) β k)
    exact ⟨hm,1,fun p => r102_mesh_dyad_cap β k p y⟩
  · exact fun p => r102_mesh_dyad_cap β k p y

theorem r102_mesh_cov_limit (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) {y : ℝ × ℝ}
    (h1 : y.1 ∈ Icc (0:ℝ) 1) (h2 : y.2 ∈ Icc (0:ℝ) 1) :
    Tendsto (fun k => r102MeshCov Γ β K k y) atTop (𝓝 (r102RingCov Γ β K y)) :=
  r102_mesh_E_limit hg hb K h1 h2

/-- Exact fixed-circle passage for zero-bias mixed-current products.
The two internal clock variables use unit-clock probability measure;
conversion from ordinary physical time contributes β², not 2β².
The discrete inequality is an explicit input (not a new current theorem). -/
theorem r102_zero_bias_current_passage (hg : 0 ≤ Γ) (hb : 0 < β) (J L : Kern)
    {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    {W : (ℝ × ℝ) → ℝ} (hW : Integrable W clock2)
    (finite : ∀ k, r102MeshCov Γ β J k (x,z) - r102MeshCov Γ β L k (x,z) ≤
      β^2 * ∫ u, r102MeshCov Γ β L k (x,u.1) * W u *
        r102MeshCov Γ β J k (u.2,z) ∂clock2) :
    r102RingCov Γ β J (x,z) - r102RingCov Γ β L (x,z) ≤
      β^2 * ∫ u, r102RingCov Γ β L (x,u.1) * W u * r102RingCov Γ β J (u.2,z) ∂clock2 := by
  apply le_of_tendsto_of_tendsto
    ((r102_mesh_cov_limit hg hb J hx hz).sub (r102_mesh_cov_limit hg hb L hx hz)) _
    (Eventually.of_forall finite)
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun u => |W u|)
  · intro k
    exact (((r102_mesh_cov_meas hg hb L k).comp
      (measurable_const.prodMk measurable_fst)).aestronglyMeasurable.mul
      hW.aestronglyMeasurable).mul (((r102_mesh_cov_meas hg hb J k).comp
        (measurable_snd.prodMk measurable_const)).aestronglyMeasurable)
  · exact hW.abs
  · intro k
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (r102_mesh_cov_cap hg hb J k (u.2,z))).trans
      (mul_le_of_le_one_left (abs_nonneg _) (r102_mesh_cov_cap hg hb L k (x,u.1)))
  · filter_upwards [ae_clock] with u hu
    exact ((r102_mesh_cov_limit hg hb L hx hu.1).mul tendsto_const_nhds).mul
      (r102_mesh_cov_limit hg hb J hu.2 hz)

end SK
end
end
#print axioms SK.r102_round_mem_pins
#print axioms SK.r102_mesh_dyad_congr_pins
#print axioms SK.r102_mesh_mark_congr_pins
#print axioms SK.r102_mesh_cov_meas
#print axioms SK.r102_ring_cov_meas
#print axioms SK.r102_mesh_cov_cap
#print axioms SK.r102_mesh_cov_limit
#print axioms SK.r102_zero_bias_current_passage
