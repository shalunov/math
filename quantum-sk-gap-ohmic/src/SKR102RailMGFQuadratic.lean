module
public import SKR102RailMGFMesh

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Set Finset ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {Γ β : ℝ}

def r102AbsRailPair (f : ClockVector) (z : ℝ×ℝ) : ℝ := |f z.1| * |f z.2|

private theorem r102_absRailPair_meas (f : ClockVector) : Measurable (r102AbsRailPair f) :=
  (((Lp.stronglyMeasurable f).measurable.comp measurable_fst).abs).mul
    (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).abs)

private theorem r102_absRailPair_int (f : ClockVector) : Integrable (r102AbsRailPair f) clock2 :=
  (((Lp.memLp f).integrable (by norm_num)).abs.mul_prod ((Lp.memLp f).integrable (by norm_num)).abs)

def r102GridAbsRailTest (f : ClockVector) (k : ℕ) (i : Fin (k+1)) : ℝ :=
  ∫ u in r102GridCell k i,|f u| ∂clock

private theorem r102_grid_abs (f : ClockVector) (k : ℕ) (i : Fin (k+1)) :
    |r102GridRailTest f k i|≤r102GridAbsRailTest f k i := abs_integral_le_integral_abs ..

def r102GridCov (Γ β : ℝ) (K : Kern) (k : ℕ) (ij : Fin (k+1) × Fin (k+1)) :=
  r102MeshCov Γ β K k (r102GridPin k ij.1,r102GridPin k ij.2)

private theorem r102_round_pin (k : ℕ) (i : Fin (k+1)) :
    roundTime k (r102GridPin k i)=r102GridPin k i := by
  unfold roundTime r102GridPin
  have h : ((i:ℝ)+1)/((k:ℝ)+1)*((k:ℝ)+1)=((i.val:ℤ)+1:ℤ) := by
    push_cast
    field_simp
  rw [h,Int.ceil_intCast]
  push_cast
  rfl

private theorem r102_grid_cov_cell (Γ β : ℝ) (K : Kern) (k : ℕ)
    {z : ℝ×ℝ} {ij : Fin (k+1)×Fin (k+1)} (hz : z∈r102GridCellPair k ij) :
    r102MeshCov Γ β K k z=r102GridCov Γ β K k ij := by
  unfold r102GridCov r102MeshCov
  congr 1
  funext p
  have e₁ : roundTime k z.1 = r102GridPin k ij.1 := hz.1
  have e₂ : roundTime k z.2 = r102GridPin k ij.2 := hz.2
  simp [r102MeshDyad,e₁,e₂,r102_round_pin]

theorem r102_mesh_abs_field_cov_grid (hg : 0≤Γ) (hb : 0<β) (K : Kern) (f : ClockVector) (k : ℕ) :
    (∫ z,r102AbsRailPair f z * r102MeshCov Γ β K k z ∂clock2) =
      ∑ ij,r102GridAbsRailTest f k ij.1*r102GridAbsRailTest f k ij.2*r102GridCov Γ β K k ij := by
  have hi : Integrable (fun z=>r102AbsRailPair f z*r102MeshCov Γ β K k z) clock2 :=
    (r102_absRailPair_int f).abs.mono' ((r102_absRailPair_meas f).mul (r102_mesh_cov_meas hg hb K k)).aestronglyMeasurable
      (Eventually.of_forall fun z=>by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (r102_mesh_cov_cap hg hb K k z))
  rw [r102_grid_cell_pair_sum k hi]
  refine Finset.sum_congr rfl (fun ij _=>?_ )
  rw [setIntegral_congr_fun (r102_grid_cell_pair_meas k ij)
    (g:=fun z=>r102AbsRailPair f z*r102GridCov Γ β K k ij)
    (fun z hz=>by rw [r102_grid_cov_cell Γ β K k hz]),integral_mul_const]
  congr 1
  unfold r102GridAbsRailTest r102GridCellPair clock2 r102AbsRailPair
  rw [← Measure.prod_restrict]
  exact integral_prod_mul (fun u=>|f u|) (fun u=>|f u|)

theorem r102_mesh_abs_field_cov_limit (hg : 0≤Γ) (hb : 0<β) (K : Kern) (f : ClockVector) :
    Tendsto (fun k=>∫ z,r102AbsRailPair f z*r102MeshCov Γ β K k z ∂clock2) atTop
      (𝓝 (∫ z,r102AbsRailPair f z*r102RingCov Γ β K z ∂clock2)) := by
  refine tendsto_integral_of_dominated_convergence (fun z=>|r102AbsRailPair f z|)
    (fun k=>((r102_absRailPair_meas f).mul (r102_mesh_cov_meas hg hb K k)).aestronglyMeasurable)
    (r102_absRailPair_int f).abs (fun k=>?_ ) ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (r102_mesh_cov_cap hg hb K k z)
  · filter_upwards [ae_clock] with z hz
    exact (r102_mesh_cov_limit hg hb K hz.1 hz.2).const_mul (r102AbsRailPair f z)

/-- Transfer the finite signed-MGF bound to the continuum quadratic
form without any uniform finite grid row-sum estimate. Positivity
is needed only to enlarge |integral w| to integral |w| per cell. -/
theorem r102_signed_MGF_from_grid_cov (hg : 0≤Γ) (hb : 0<β) (K : Kern) (f : ClockVector)
    (hc : ∀ k ij,0≤r102GridCov Γ β K k ij)
    (hm : ∀ k,r102MeshRailMGF Γ β K f k ≤
      Real.exp ((∑ ij,|r102GridRailTest f k ij.1| * |r102GridRailTest f k ij.2| *
        r102GridCov Γ β K k ij)/2)) :
    (∫ x,Real.exp (inner ℝ f (spinVector x)) ∂markedSite Γ β K)≤
      Real.exp ((∫ z,r102AbsRailPair f z*r102RingCov Γ β K z ∂clock2)/2) := by
  apply le_of_tendsto_of_tendsto (r102_arbitrary_mesh_MGF_limit hg hb K f)
    (Real.continuous_exp.continuousAt.tendsto.comp
      ((r102_mesh_abs_field_cov_limit hg hb K f).div_const (2:ℝ)))
  filter_upwards with k
  refine (hm k).trans (Real.exp_le_exp.mpr ?_)
  change _ ≤ (∫ z,r102AbsRailPair f z*r102MeshCov Γ β K k z ∂clock2)/2
  rw [r102_mesh_abs_field_cov_grid hg hb K f]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum (fun ij _=>mul_le_mul_of_nonneg_right
    (mul_le_mul (r102_grid_abs f k ij.1) (r102_grid_abs f k ij.2)
      (abs_nonneg _) ((abs_nonneg _).trans (r102_grid_abs f k ij.1))) (hc k ij))

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.r102_mesh_abs_field_cov_grid
#print axioms SK.ProjectedOverlap.r102_mesh_abs_field_cov_limit
#print axioms SK.ProjectedOverlap.r102_signed_MGF_from_grid_cov
