module
public import SKR102ExactBiasedMesh

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

def r102GridPin (k : ℕ) (i : Fin (k+1)) : ℝ := ((i:ℝ)+1)/((k:ℝ)+1)

def r102GridCell (k : ℕ) (i : Fin (k+1)) : Set ℝ :=
  {u | roundTime k u = r102GridPin k i}

def r102GridCellPair (k : ℕ) (i : Fin (k+1) × Fin (k+1)) : Set (ℝ × ℝ) :=
  r102GridCell k i.1 ×ˢ r102GridCell k i.2

theorem r102_grid_pin_injective (k : ℕ) : Function.Injective (r102GridPin k) := by
  intro i j h
  unfold r102GridPin at h
  rw [div_left_inj' (by positivity : (k:ℝ)+1 ≠ 0),add_left_inj] at h
  exact Fin.ext (by exact_mod_cast h)

theorem r102_grid_cell_meas (k : ℕ) (i : Fin (k+1)) : MeasurableSet (r102GridCell k i) :=
  r102_round_meas k (measurableSet_singleton (r102GridPin k i))

theorem r102_grid_cell_pair_meas (k : ℕ) (i : Fin (k+1) × Fin (k+1)) :
    MeasurableSet (r102GridCellPair k i) :=
  (r102_grid_cell_meas k i.1).prod (r102_grid_cell_meas k i.2)

theorem r102_grid_cell_exists (k : ℕ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    ∃ i, u ∈ r102GridCell k i := by
  let z : ℤ := ⌈u*((k:ℝ)+1)⌉
  have hz0 : 0 < z := Int.lt_ceil.mpr (by exact_mod_cast mul_pos hu.1 (by positivity : 0 < (k:ℝ)+1))
  have hz1 : z ≤ (k:ℤ)+1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact mul_le_of_le_one_left (by positivity) hu.2
  have hz : (z.toNat : ℤ)=z := Int.toNat_of_nonneg hz0.le
  let i : Fin (k+1) := ⟨z.toNat-1,by omega⟩
  refine ⟨i,?_⟩
  change (z:ℝ)/((k:ℝ)+1) = ((i:ℝ)+1)/((k:ℝ)+1)
  congr 1
  have e : (i.val:ℤ)+1=z := by dsimp [i]; omega
  exact_mod_cast e.symm

theorem r102_grid_cell_disjoint (k : ℕ) : Pairwise (fun i j => Disjoint (r102GridCell k i) (r102GridCell k j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro u hi hj
  exact hij (r102_grid_pin_injective k (hi.symm.trans hj))

theorem r102_grid_cell_pair_disjoint (k : ℕ) :
    Pairwise (fun i j => Disjoint (r102GridCellPair k i) (r102GridCellPair k j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro u hi hj
  exact hij (Prod.ext (r102_grid_pin_injective k (hi.1.symm.trans hj.1))
    (r102_grid_pin_injective k (hi.2.symm.trans hj.2)))

theorem r102_grid_cells_ae (k : ℕ) : ∀ᵐ u ∂clock, u ∈ ⋃ i, r102GridCell k i := by
  have hc : ∀ᵐ u ∂clock, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hc] with u hu
  exact Set.mem_iUnion.mpr (r102_grid_cell_exists k hu)

theorem r102_grid_cell_pairs_ae (k : ℕ) :
    ∀ᵐ u ∂clock2, u ∈ ⋃ i, r102GridCellPair k i := by
  have h : ∀ᵐ u ∂clock2, u.1 ∈ Ioc (0:ℝ) 1 ∧ u.2 ∈ Ioc (0:ℝ) 1 := by
    unfold clock2 clock
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [h] with u hu
  obtain ⟨i,hi⟩ := r102_grid_cell_exists k hu.1
  obtain ⟨j,hj⟩ := r102_grid_cell_exists k hu.2
  exact Set.mem_iUnion.mpr ⟨(i,j),hi,hj⟩

theorem r102_grid_cell_sum (k : ℕ) {f : ℝ → ℝ} (hf : Integrable f clock) :
    (∫ u, f u ∂clock) = ∑ i, ∫ u in r102GridCell k i, f u ∂clock := by
  rw [integral_eq_setIntegral (r102_grid_cells_ae k)]
  exact integral_iUnion_fintype (r102_grid_cell_meas k) (r102_grid_cell_disjoint k)
    (fun _ => hf.integrableOn)

theorem r102_grid_cell_pair_sum (k : ℕ) {f : (ℝ × ℝ) → ℝ} (hf : Integrable f clock2) :
    (∫ u, f u ∂clock2) = ∑ i, ∫ u in r102GridCellPair k i, f u ∂clock2 := by
  rw [integral_eq_setIntegral (r102_grid_cell_pairs_ae k)]
  exact integral_iUnion_fintype (r102_grid_cell_pair_meas k) (r102_grid_cell_pair_disjoint k)
    (fun _ => hf.integrableOn)

def r102GridSpin (β : ℝ) (k : ℕ) (p : History 1) (i : Fin (k+1)) : ℝ :=
  s (rail β p (r102GridPin k i)) 0

def r102GridK (K : Kern) (k : ℕ) (i : Fin (k+1) × Fin (k+1)) : ℝ :=
  ∫ u in r102GridCellPair k i, K u ∂clock2

def r102GridWeight (k : ℕ) (i : Fin (k+1)) : ℝ := clock.real (r102GridCell k i)

theorem r102_grid_weight_nonneg (k : ℕ) (i : Fin (k+1)) : 0 ≤ r102GridWeight k i :=
  ENNReal.toReal_nonneg

theorem r102_grid_K_nonneg {K : Kern} (hK : ∀ᵐ y ∂clock2, 0 ≤ K y)
    (k : ℕ) (i : Fin (k+1) × Fin (k+1)) : 0 ≤ r102GridK K k i :=
  integral_nonneg_of_ae (ae_mono Measure.restrict_le_self hK)

/-- Exact physical linear field on the pin graph. In particular constant
positive/negative h gives finite fields of one sign, as needed for the ghost. -/
theorem r102_mesh_bias_grid (β h : ℝ) (k : ℕ) (p : History 1) :
    r102MeshBias β h k p = h*β * ∑ i, r102GridWeight k i * r102GridSpin β k p i := by
  unfold r102MeshBias
  congr 1
  have hi : Integrable (r102MeshSpin β k p) clock :=
    Integrable.of_bound (Measurable.of_uncurry_left (f:=r102MeshSpin β k)
      (r102_mesh_spin_joint β k)).aestronglyMeasurable 1
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs,r102_mesh_spin_abs])
  rw [r102_grid_cell_sum k hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_congr_fun (r102_grid_cell_meas k i) (g := fun _ => r102GridSpin β k p i)
    (fun u hu => by simp [r102MeshSpin,r102GridSpin,show roundTime k u=r102GridPin k i from hu])]
  simp [r102GridWeight]

/-- Exact finite interaction, not a pointwise quadrature of an L² field.
The ordered off-diagonal pair labels here can be retained as parallel
bonds (diagonal entries are constants because each spin squares to one). -/
theorem r102_mesh_mark_grid (β : ℝ) (K : Kern) (k : ℕ) (p : History 1) :
    r102MeshMark β K k p =
      ∑ i : Fin (k+1) × Fin (k+1), r102GridK K k i *
        (r102GridSpin β k p i.1 * r102GridSpin β k p i.2) := by
  simp only [r102MeshMark,Nat.cast_one,one_mul]
  have hi : Integrable (fun u => K u * r102MeshDyad β k p u) clock2 :=
    (r102_mark_abs_int K).mono' (r102_mesh_mark_integrand_meas β K k p).aestronglyMeasurable
      (Eventually.of_forall (r102_mesh_mark_integrand_cap β K k p))
  rw [r102_grid_cell_pair_sum k hi]
  apply Finset.sum_congr rfl
  intro i _
  have e (u : ℝ × ℝ) (hu : u ∈ r102GridCellPair k i) : r102MeshDyad β k p u =
      r102GridSpin β k p i.1 * r102GridSpin β k p i.2 := by
    simp [r102MeshDyad,r102GridSpin,show roundTime k u.1=r102GridPin k i.1 from hu.1,
      show roundTime k u.2=r102GridPin k i.2 from hu.2,overlap]
  rw [setIntegral_congr_fun (r102_grid_cell_pair_meas k i)
      (g:=fun u => K u * (r102GridSpin β k p i.1 * r102GridSpin β k p i.2))
      (fun u hu => by rw [e u hu]),integral_mul_const,r102GridK]

/-- Positive-part cell error: no Riemann approximation and no boundary
support assumptions on the mark are needed. -/
theorem r102_grid_positive_increment {K L : Kern} (k : ℕ)
    (i : Fin (k+1) × Fin (k+1)) :
    max 0 (r102GridK K k i-r102GridK L k i) ≤
      ∫ u in r102GridCellPair k i, max 0 (K u-L u) ∂clock2 := by
  have a : Integrable (fun u => K u) clock2 := (Lp.memLp K).integrable (by norm_num)
  have b : Integrable (fun u => L u) clock2 := (Lp.memLp L).integrable (by norm_num)
  have h0 : Integrable (fun _ : ℝ × ℝ => (0:ℝ)) clock2 := integrable_const _
  have h : Integrable (fun u => max 0 (K u-L u)) clock2 := h0.sup (a.sub b)
  apply max_le
  · exact integral_nonneg fun _ => le_max_left _ _
  · unfold r102GridK
    rw [← integral_sub a.integrableOn b.integrableOn]
    exact integral_mono (a.sub b).integrableOn h.integrableOn (fun _ => le_max_right _ _)

end SK
end
end
#print axioms SK.r102_grid_pin_injective
#print axioms SK.r102_grid_cell_meas
#print axioms SK.r102_grid_cell_pair_meas
#print axioms SK.r102_grid_cell_exists
#print axioms SK.r102_grid_cell_disjoint
#print axioms SK.r102_grid_cell_pair_disjoint
#print axioms SK.r102_grid_cells_ae
#print axioms SK.r102_grid_cell_pairs_ae
#print axioms SK.r102_grid_cell_sum
#print axioms SK.r102_grid_cell_pair_sum
#print axioms SK.r102_grid_weight_nonneg
#print axioms SK.r102_grid_K_nonneg
#print axioms SK.r102_mesh_bias_grid
#print axioms SK.r102_mesh_mark_grid
#print axioms SK.r102_grid_positive_increment
