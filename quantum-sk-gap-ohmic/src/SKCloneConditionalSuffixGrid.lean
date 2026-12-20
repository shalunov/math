module
public import SKFSuffix
public import SKCloneUniformFiniteDifference

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Classical
namespace SK

variable {α : Measure ↥Band} [IsProbabilityMeasure α] {F : ℝ→ℝ} {C β s : ℝ}

def cloneRescaledSuffixGrid (β : ℝ) (α : Measure ↥Band) (F : ℝ→ℝ)
    (t : ℝ) (k : ℕ) : ℝ→ℝ :=
  heatTower (slabMass (rescaledLaw t α) k) (treeSite (flowScale β t) k) (k+1) F

/-- The uniform suffix heat limit holds for any unit-slope
terminal, not just the physical zero-test scalar terminal log. -/
theorem clone_uniform_rescaled_suffix_grid (hF : controlledLog C F) (hSlope : unitSlope F)
    {t : ℕ→ℝ} {k : ℕ→ℕ} (ht : Tendsto t atTop (𝓝 s)) (hk : Tendsto k atTop atTop) :
    TendstoUniformly (fun j=>cloneRescaledSuffixGrid β α F (t j) (k j))
      (movingValue β α F s) atTop := by
  have hf : Tendsto (fun j=>flowScale β (t j)) atTop (𝓝 (flowScale β s)) :=
    ((ht.const_sub 1).const_mul (β^2)).sqrt
  obtain ⟨M,hM⟩ := hf.abs.bddAbove_range
  have hm (j : ℕ) : |flowScale β (t j)|≤M := hM ⟨j,rfl⟩
  have hW (j : ℕ) : width (flowScale β (t j)) (k j)≤|width M (k j)| := by
    unfold width
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans ((hm j).trans (le_abs_self _)))
      (Real.sqrt_nonneg _)
  have he := ((cell_vanish M).comp hk).abs
  change Tendsto (fun j=>|width M (k j)|) atTop (𝓝 |(0:ℝ)|) at he
  rw [abs_zero] at he
  have hz : Tendsto (fun j=>width (flowScale β (t j)) (k j)) atTop (𝓝 0) :=
    squeeze_zero (fun j=>by unfold flowScale width; positivity) hW he
  have hm' := (modulus_null hz).const_mul 2
  rw [mul_zero] at hm'
  refine Metric.tendstoUniformly_iff.mpr (fun ε hε=>?_ )
  filter_upwards [hm'.eventually_lt_const (half_pos hε),
    moving_close (α:=α) hF hSlope β ht (half_pos hε)] with j hj hsuf x
  have h := continuum_bounds hF hSlope (flowScale β (t j)) (rescaledLaw (t j) α) x (k j)
  change movingValue β α F (t j) x≤cloneRescaledSuffixGrid β α F (t j) (k j) x ∧
    cloneRescaledSuffixGrid β α F (t j) (k j) x≤movingValue β α F (t j) x+
      2*heatModulus (width (flowScale β (t j)) (k j)) at h
  rw [Real.dist_eq,abs_lt]
  have H := abs_lt.mp (hsuf x)
  constructor <;> linarith only [h.1,h.2,hj,H.1,H.2]

set_option linter.unusedSectionVars false in
/-- Exact alignment with the original uniform physical clock
after deleting the prefix. It changes neither the law of the real
increments nor the cutoff's CDF convention. -/
theorem clone_suffix_grid_align (hβ : 0<β) (F : ℝ→ℝ) {i k : ℕ} (hi : i≤k) :
    suffix F (slabMass α k) (width β k) (k+1) i =
      cloneRescaledSuffixGrid β α F (level k i) (k-i) := by
  let j := k-i
  have e : k=i+j := by unfold j;omega
  have hy := aligned_width hβ e
  rw [suffix,show k+1-i=j+1 by omega,cloneRescaledSuffixGrid]
  change heatTower (fun a=>slabMass α k (a+i)) (fun _=>width β k) (j+1) F =
    heatTower (slabMass (rescaledLaw (level k i) α) j) (treeSite (flowScale β (level k i)) j) (j+1) F
  have hw : treeSite (flowScale β (level k i)) j = (fun _=>width β k) := funext fun _=>hy
  rw [hw]
  exact tower_masses F _ _ (aligned_mass α e)

end SK
end
end
#print axioms SK.clone_uniform_rescaled_suffix_grid
#print axioms SK.clone_suffix_grid_align
