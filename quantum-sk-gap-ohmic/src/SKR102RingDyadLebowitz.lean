module
public import SKR102FiniteDyadLebowitz
public import SKR102RingCovMonotone

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace SK
open RandomCurrent

variable {Γ β : ℝ}

def r102MeshDyadCov (Γ β : ℝ) (K : Kern) (k : ℕ) (y z : ℝ×ℝ) : ℝ :=
  expoE (freeLoops 1 Γ β) (r102MeshMark β K k)
    (fun p=>r102MeshDyad β k p y*r102MeshDyad β k p z) -
  r102MeshCov Γ β K k y*r102MeshCov Γ β K k z

def r102RingDyadCov (Γ β : ℝ) (K : Kern) (y z : ℝ×ℝ) : ℝ :=
  expoE (freeLoops 1 Γ β) (localMark β K)
    (fun p=>crossQ β p p y*crossQ β p p z) -
  r102RingCov Γ β K y*r102RingCov Γ β K z

def r102DyadComparison (C : (ℝ×ℝ)→ℝ) (y z : ℝ×ℝ) : ℝ :=
  C (y.1,z.1)*C (z.2,y.2)+C (y.1,z.2)*C (z.1,y.2)

theorem r102_mesh_product_E_limit (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    {y z : ℝ×ℝ} (hy1 : y.1∈Icc (0:ℝ) 1) (hy2 : y.2∈Icc (0:ℝ) 1)
    (hz1 : z.1∈Icc (0:ℝ) 1) (hz2 : z.2∈Icc (0:ℝ) 1) :
    Tendsto (fun k=>expoE (freeLoops 1 Γ β) (r102MeshMark β K k)
      (fun p=>r102MeshDyad β k p y*r102MeshDyad β k p z)) atTop
      (𝓝 (expoE (freeLoops 1 Γ β) (localMark β K) (fun p=>crossQ β p p y*crossQ β p p z))) := by
  have := free_prob hg hb 1
  apply r102_normalized_expo_limit (r102_mesh_mark_meas β K)
    (B:=(1:ℕ)*(∫ z, |K z| ∂clock2))
  · intro k
    exact (Measurable.of_uncurry_right (f:=r102MeshDyad (n:=1) β k) (y:=y)
      (r102_mesh_dyad_joint β k)).mul
      (Measurable.of_uncurry_right (f:=r102MeshDyad (n:=1) β k) (y:=z)
      (r102_mesh_dyad_joint β k))
  · exact fun k p=>(le_abs_self _).trans (r102_mesh_mark_cap β K k p)
  · intro k p
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (r102_mesh_dyad_cap β k p z)).trans
      (r102_mesh_dyad_cap β k p y)
  · exact local_tilt_tame β K 1
  · exact r102_mesh_mark_limit hb.le K
  · intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [r102_mesh_dyad_eventually hb.le p hy1 hy2,
      r102_mesh_dyad_eventually hb.le p hz1 hz2] with k a b
    rw [a,b]

theorem r102_mesh_dyad_cov_limit (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    {y z : ℝ×ℝ} (hy1 : y.1∈Icc (0:ℝ) 1) (hy2 : y.2∈Icc (0:ℝ) 1)
    (hz1 : z.1∈Icc (0:ℝ) 1) (hz2 : z.2∈Icc (0:ℝ) 1) :
    Tendsto (fun k=>r102MeshDyadCov Γ β K k y z) atTop (𝓝 (r102RingDyadCov Γ β K y z)) :=
  (r102_mesh_product_E_limit hg hb K hy1 hy2 hz1 hz2).sub
    ((r102_mesh_cov_limit hg hb K hy1 hy2).mul (r102_mesh_cov_limit hg hb K hz1 hz2))

theorem r102_mesh_dyad_cov_eq_grid (hg : 0 < Γ) (hb : 0 < β) (K : Kern) (k : ℕ)
    {a : ℝ} {l : List ℝ} (hs : (r102GridPinSet k).sort (·≤·)=a::l)
    {y z : ℝ×ℝ} {i j u v : Fin (k+1)}
    (hy1 : y.1∈r102GridCell k i) (hy2 : y.2∈r102GridCell k j)
    (hz1 : z.1∈r102GridCell k u) (hz2 : z.2∈r102GridCell k v) :
    let E := r102BackboneEdges β k a a l
    r102MeshDyadCov Γ β K k y z =
      r102NormalizedCov (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
        (r102BondSpin i j) (r102BondSpin u v) := by
  let E := r102BackboneEdges β k a a l
  have e : r102MeshTilt β 0 K k = r102MeshMark β K k := by funext p; simp [r102MeshTilt,r102MeshBias]
  have h : r102IsingBias β 0 k=fun _=>0 := by funext j; simp [r102IsingBias]
  have t (p : History 1) : r102MeshDyad β k p y*r102MeshDyad β k p z =
      r102BondSpin i j (r102GridSample β k p)*r102BondSpin u v (r102GridSample β k p) := by
    rcases y with ⟨a,b⟩
    rcases z with ⟨c,d⟩
    rw [r102_mesh_dyad_on_cell β k p hy1 hy2,r102_mesh_dyad_on_cell β k p hz1 hz2]
    rfl
  have mk :
      expoE (freeLoops 1 Γ β) (r102MeshMark β K k)
          (fun p=>r102MeshDyad β k p y*r102MeshDyad β k p z) =
        weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E) 0
          (fun σ=>r102BondSpin i j σ*r102BondSpin u v σ) := by
    calc
      _ = expoE (freeLoops 1 Γ β) (r102MeshTilt β 0 K k)
          (fun p=>r102BondSpin i j (r102GridSample β k p)*r102BondSpin u v (r102GridSample β k p)) := by
        rw [e]
        congr 1
        exact funext t
      _ = weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
          (r102IsingBias β 0 k) (fun σ=>r102BondSpin i j σ*r102BondSpin u v σ) :=
        r102_actual_ising_normalized hg hb 0 K k hs (fun σ=>r102BondSpin i j σ*r102BondSpin u v σ)
      _ = _ := by rw [h]; rfl
  rcases y with ⟨a1,a2⟩
  rcases z with ⟨b1,b2⟩
  unfold r102MeshDyadCov r102NormalizedCov
  rw [mk,r102_actual_ising_zero_bias hg hb K k hs hy1 hy2,
    r102_actual_ising_zero_bias hg hb K k hs hz1 hz2]
  rfl

/-- Exact real quantum-ring dyad covariance bounded by both pairings
of the original ring law. The four pin pairs lie in the support
(0,1] of the unit clock; no derivative of the limiting law is taken. -/
theorem r102_actual_ring_lebowitz (hg : 0 < Γ) (hb : 0 < β) (K : Kern)
    (hK : ∀ᵐ w ∂clock2,0≤K w)
    {y z : ℝ×ℝ} (hy1 : y.1∈Ioc (0:ℝ) 1) (hy2 : y.2∈Ioc (0:ℝ) 1)
    (hz1 : z.1∈Ioc (0:ℝ) 1) (hz2 : z.2∈Ioc (0:ℝ) 1) :
    0 ≤ r102RingDyadCov Γ β K y z ∧
      r102RingDyadCov Γ β K y z ≤ r102DyadComparison (r102RingCov Γ β K) y z := by
  have m (k : ℕ) : 0≤r102MeshDyadCov Γ β K k y z ∧
      r102MeshDyadCov Γ β K k y z ≤ r102DyadComparison (r102MeshCov Γ β K k) y z := by
    obtain ⟨a,l,hs⟩ := r102_sorted_grid_nonempty k
    obtain ⟨i,hi⟩ := r102_grid_cell_exists k hy1
    obtain ⟨j,hj⟩ := r102_grid_cell_exists k hy2
    obtain ⟨u,hu⟩ := r102_grid_cell_exists k hz1
    obtain ⟨v,hv⟩ := r102_grid_cell_exists k hz2
    let E := r102BackboneEdges β k a a l
    have ha : a∈r102GridPinSet k := r102_sort_grid_mem k (by rw [hs]; exact List.mem_cons_self)
    have hl : ∀ b ∈ l, b∈r102GridPinSet k := fun b hm=>r102_sort_grid_mem k
      (by rw [hs]; exact List.mem_cons_of_mem a hm)
    have ho : (a::l).Pairwise (·<·) := by rw [← hs]; exact r102_sorted_grid_strict k
    have hp := r102_backbone_duration_pos hb k ha ha hl ho
    have nn := r102_actual_ising_coupling_nonneg hg hK E hp
    let e : R102BondLabels E := Sum.inr (u,v)
    have lo := r102_actual_finite_bond_cov_nonneg (r102IsingLeft E) (r102IsingRight E) nn e i j
    have up := r102_actual_finite_lebowitz (r102IsingLeft E) (r102IsingRight E) nn e i j
    have h := r102_mesh_dyad_cov_eq_grid hg hb K k hs hi hj hu hv
    rw [h]
    refine ⟨lo,?_⟩
    rcases y with ⟨x,y⟩
    rcases z with ⟨s,t⟩
    unfold r102DyadComparison
    rw [r102_actual_ising_zero_bias hg hb K k hs hi hu,r102_actual_ising_zero_bias hg hb K k hs hv hj,
      r102_actual_ising_zero_bias hg hb K k hs hi hv,r102_actual_ising_zero_bias hg hb K k hs hu hj]
    exact up
  have la := r102_mesh_dyad_cov_limit hg.le hb K (Ioc_subset_Icc_self hy1) (Ioc_subset_Icc_self hy2)
    (Ioc_subset_Icc_self hz1) (Ioc_subset_Icc_self hz2)
  have lb {x z : ℝ} (hx : x∈Ioc (0:ℝ) 1) (hz : z∈Ioc (0:ℝ) 1) :=
    r102_mesh_cov_limit (y:=(x,z)) hg.le hb K (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hz)
  have lt : Tendsto (fun k=>r102DyadComparison (r102MeshCov Γ β K k) y z) atTop
      (𝓝 (r102DyadComparison (r102RingCov Γ β K) y z)) :=
    ((lb hy1 hz1).mul (lb hz2 hy2)).add ((lb hy1 hz2).mul (lb hz1 hy2))
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds la (fun k=>(m k).1),
    le_of_tendsto_of_tendsto' la lt (fun k=>(m k).2)⟩

end SK
end
end
#print axioms SK.r102_mesh_product_E_limit
#print axioms SK.r102_mesh_dyad_cov_limit
#print axioms SK.r102_mesh_dyad_cov_eq_grid
#print axioms SK.r102_actual_ring_lebowitz
