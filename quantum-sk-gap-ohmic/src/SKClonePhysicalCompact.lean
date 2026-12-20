module
public import SKCloneClockDiscretization

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {n : ℕ} {β : ℝ}

theorem clone_mesh_cell_difference (hb : 0<β) (k : ℕ) (p r : History n)
    (hp : valid β 0 p.count p.tape) (hr : valid β 0 r.count r.tape)
    {i : CloneGrid k} {u : ℝ×ℝ} (hu : u∈r102GridCellPair k i) :
    |crossQ β p r u-crossQ β p r (r102GridPin k i.1,r102GridPin k i.2)| ≤
      2*(Jumps (clonePhysicalCell β k i.1) p:ℝ)/n +
      2*(Jumps (clonePhysicalCell β k i.2) r:ℝ)/n := by
  have h (j : Fin (k+1)) (t : ℝ) (ht : t∈r102GridCell k j) :
      β*t∈Icc (β*cloneLower k j) (β*r102GridPin k j) ∧
      β*r102GridPin k j∈Icc (β*cloneLower k j) (β*r102GridPin k j) := by
    rw [clone_grid_cell_interval] at ht
    exact ⟨⟨mul_le_mul_of_nonneg_left ht.1.le hb.le,
      mul_le_mul_of_nonneg_left ht.2 hb.le⟩,
      ⟨mul_le_mul_of_nonneg_left (ht.1.le.trans ht.2) hb.le,le_rfl⟩⟩
  exact original_pin_pair_le (h i.1 u.1 hu.1).1 (h i.1 u.1 hu.1).2
    (h i.2 u.2 hu.2).1 (h i.2 u.2 hu.2).2 p r hp hr

theorem clone_grid_double_sum {k : ℕ} (a b : Fin (k+1)→ℝ) :
    (∑ i : CloneGrid k, (a i.1 + b i.2)) =
      ((k:ℝ)+1)*((∑ j,a j)+(∑ j,b j)) := by
  rw [Fintype.sum_prod_type,mul_add]
  simp_rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin,Nat.cast_add,Nat.cast_one,← Finset.mul_sum]

/-- Uniform strong-L² compactness estimate on the literal overlap of
    two physical tapes. No premise of mesh convergence is added. -/
theorem clone_mesh_actual_L2 (hb : 0<β) (hn : 0<n) (k : ℕ) (p r : History n)
    (hp : valid β 0 p.count p.tape) (hr : valid β 0 r.count r.tape) :
    ‖Rblock β p r-cloneMeshFor β k p r‖^2 ≤
      4*(((p.count:ℝ)+(r.count:ℝ))/n)/((k:ℝ)+1) := by
  let M := cloneMeshFor β k p r
  let a : Fin (k+1)→ℝ := fun j=>Jumps (clonePhysicalCell β k j) p
  let b : Fin (k+1)→ℝ := fun j=>Jumps (clonePhysicalCell β k j) r
  let U : (ℝ×ℝ)→ℝ := fun u=>(crossQ β p r u-M u)^2
  have hw (i : CloneGrid k) : ∀ᵐ u ∂clock2.restrict (r102GridCellPair k i),
      U u≤(4/(n:ℝ))*(a i.1+b i.2) := by
    have hM := ae_mono (μ := clock2.restrict (r102GridCellPair k i))
      Measure.restrict_le_self (clone_mesh_apply k
        (fun ij => crossQ β p r (r102GridPin k ij.1,r102GridPin k ij.2)))
    filter_upwards [hM,ae_restrict_mem (r102_grid_cell_pair_meas k i)] with u h₁ h₂
    have hm : M u=crossQ β p r (r102GridPin k i.1,r102GridPin k i.2) := h₁ i h₂
    have hc₁ := cross_cap β p r u
    have hc₂ := cross_cap β p r (r102GridPin k i.1,r102GridPin k i.2)
    have hc : |crossQ β p r u-M u|≤2 := by rw [hm]; exact (abs_sub _ _).trans (by linarith)
    have hp₁ : |crossQ β p r u-M u| ≤ 2*(a i.1+b i.2)/n := by
      rw [hm,mul_add,add_div]
      exact clone_mesh_cell_difference hb k p r hp hr h₂
    have hs : (crossQ β p r u-M u)^2≤2*|crossQ β p r u-M u| := by
      nlinarith [mul_nonneg (abs_nonneg (crossQ β p r u-M u))
        (sub_nonneg.mpr hc),sq_abs (crossQ β p r u-M u)]
    calc
      U u ≤ 2*|crossQ β p r u-M u| := hs
      _ ≤ 2*(2*(a i.1+b i.2)/n) := mul_le_mul_of_nonneg_left hp₁ (by norm_num)
      _ = (4/(n:ℝ))*(a i.1+b i.2) := by ring
  have hi : Integrable U clock2 := by
    have h := (cross_mem β p r).sub (Lp.memLp M)
    have hh : U = (crossQ β p r - (M : (ℝ×ℝ)→ℝ)) *
        (crossQ β p r - (M : (ℝ×ℝ)→ℝ)) := by
      funext u
      simp only [U,Pi.mul_apply,Pi.sub_apply,sq]
    rw [hh]
    exact h.integrable_mul h
  have hnR : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hkR : (k:ℝ)+1≠0 := by positivity
  rw [clone_cross_block_distance_exact]
  change (∫ u,U u ∂clock2)≤_
  rw [r102_grid_cell_pair_sum k hi]
  calc
    (∑ i,∫ u in r102GridCellPair k i,U u ∂clock2) ≤
        ∑ i : CloneGrid k, ((4/(n:ℝ))*(a i.1+b i.2))*(((k:ℝ)+1)⁻¹)^2 := by
      apply Finset.sum_le_sum
      intro i _
      refine (integral_mono_ae hi.integrableOn (integrable_const _) (hw i)).trans_eq ?_
      rw [setIntegral_const,smul_eq_mul,clone_grid_cell_pair_mass]
      ring
    _ = (4/(n:ℝ))*(((k:ℝ)+1)⁻¹)^2 * (((k:ℝ)+1)*((∑ j,a j)+(∑ j,b j))) := by
      simp_rw [show ∀ x : ℝ, (4/(n:ℝ))*x*(((k:ℝ)+1)⁻¹)^2 =
        ((4/(n:ℝ))*(((k:ℝ)+1)⁻¹)^2)*x from fun _=>by ring,← Finset.mul_sum,clone_grid_double_sum]
    _ = (4/(n:ℝ)/((k:ℝ)+1)) * ((∑ j,a j)+(∑ j,b j)) := by field_simp
    _ ≤ (4/(n:ℝ)/((k:ℝ)+1)) * ((p.count:ℝ)+(r.count:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (clone_grid_jumps_le hb k p)
        (clone_grid_jumps_le hb k r)) (by positivity)
    _ = _ := by ring

def cloneCappedBlocks (β B : ℝ) : Set Kern :=
  { K | ∃ (n : ℕ) (p r : History n), 0<n ∧ valid β 0 p.count p.tape ∧
      valid β 0 r.count r.tape ∧ ((p.count:ℝ)+(r.count:ℝ))/n≤B ∧ K=Rblock β p r }

def cloneCompactBlocks (β B : ℝ) : Set Kern := closure (cloneCappedBlocks β B)

/-- Bounded normalized physical jump count controls a compact set
    in the original strong Hilbert mark space, uniformly in N. -/
theorem clone_compact_blocks (hb : 0<β) {B : ℝ} (_hB : 0≤B) :
    IsCompact (cloneCompactBlocks β B) := by
  unfold cloneCompactBlocks
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have hε₂ : 0<ε/2 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (4*B/(ε/2)^2)
  have hk' : 4*B/((k:ℝ)+1)<(ε/2)^2 := by
    have hh := (div_lt_iff₀ (sq_pos_of_pos hε₂)).mp hk
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [hh,sq_pos_of_pos hε₂]
  obtain ⟨T,hT,hcover⟩ := Metric.totallyBounded_iff.mp (clone_mesh_compact k).totallyBounded
    (ε/2) hε₂
  refine ⟨T,hT,?_⟩
  intro K hK
  obtain ⟨n,p,r,hn,hp,hr,hN,rfl⟩ := hK
  have hsq : ‖Rblock β p r-cloneMeshFor β k p r‖^2<(ε/2)^2 :=
    ((clone_mesh_actual_L2 hb hn k p r hp hr).trans (by gcongr)).trans_lt hk'
  have hdist : dist (Rblock β p r) (cloneMeshFor β k p r)<ε/2 := by
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε₂.le).mp hsq
  obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hcover (clone_mesh_for_mem β k p r))
  exact Set.mem_iUnion₂.mpr ⟨y,hy,by
    apply (dist_triangle _ (cloneMeshFor β k p r) _).trans_lt
    exact (add_lt_add hdist hy').trans_eq (by ring)⟩

end SK
end
end
#print axioms SK.clone_mesh_actual_L2
#print axioms SK.clone_compact_blocks
