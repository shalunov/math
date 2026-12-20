module
public import SKMTelescope

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}

def geoCell (q : ℝ) (M : BTable) := ∀ j y, 0 < j → |M j y| ≤ q^j

theorem geo_tween (a : geoCell q M) (b : geoCell q B) (p : t ∈ Set.Icc (0:ℝ) 1) :
    geoCell q (tween M B t) := by
  intro j y h
  unfold tween
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr p.2),abs_of_nonneg p.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (a j y h) (sub_nonneg.mpr p.2))
    (mul_le_mul_of_nonneg_left (b j y h) p.1)).trans_eq ?_
  ring

theorem gf_tail (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (h : primitiveCell (slabMass (overlapMarginal ρ) k l) M B A)
    (a : geoCell q M) (b : geoCell q B) (w : ∀ j y, |A j y| ≤ L*q^j) (r : ℕ → ℝ) (n : ℕ) :
    |(∑ i ∈ Finset.range n, coefficientGF ρ k l r B i) -
      ∑ i ∈ Finset.range n, coefficientGF ρ k l r M i| ≤ L*q^n := by
  have f := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Set.Icc (0:ℝ) 1) (C:=L*q^n)
    (fun t _ => (gf_diff hg hb s h r n t).hasDerivWithinAt)
    (fun t p => by rw [norm_neg,Real.norm_eq_abs];exact pin_bound ρ k l n r (geo_tween a b p) w)
    (convex_Icc _ _) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have p : tween M B 0 = M := by ext;simp [tween]
  have j : tween M B 1 = B := by ext;simp [tween]
  simpa only [p,j,Real.norm_eq_abs,sub_zero,abs_one,mul_one] using f

theorem gf_replace (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (h : primitiveCell (slabMass (overlapMarginal ρ) k l) M B A)
    (a : geoCell q M) (b : geoCell q B) (w : ∀ j y, |A j y| ≤ L*q^j)
    (q0 : 0 ≤ q) (q1 : q < 1) (r : ℕ → ℝ) {z : ℝ}
    (v : HasSum (coefficientGF ρ k l r B) z) : HasSum (coefficientGF ρ k l r M) z := by
  have e : Tendsto (fun n => (∑ i ∈ Finset.range n, coefficientGF ρ k l r B i) -
      ∑ i ∈ Finset.range n, coefficientGF ρ k l r M i) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (gf_tail hg hb s h a b w r n)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul L
  have u : Summable (coefficientGF ρ k l r M) := by
    refine Summable.of_norm_bounded (g:=fun n => q^(n+1))
      ((summable_geometric_of_lt_one q0 q1).comp_injective (add_left_injective 1)) ?_
    intro n
    rw [Real.norm_eq_abs,coefficientGF,abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1)]
    refine (div_le_self (abs_nonneg _) (by simp)).trans ?_
    unfold mixKeys bundle
    apply mark_expect_bound
    filter_upwards with x
    apply mark_expect_bound
    filter_upwards with g
    exact block_norm _ (M:=plug r M g) fun _ _ i => a _ _ i
  exact u.hasSum_iff.mpr (tendsto_nhds_unique u.hasSum.tendsto_sum_nat
    (by simpa only [sub_sub_cancel,sub_zero] using v.tendsto_sum_nat.sub e))

-- REPORTS
end SK
end
end
#check SK.geo_tween
#print axioms SK.geo_tween
#check SK.gf_tail
#print axioms SK.gf_tail
#check SK.gf_replace
#print axioms SK.gf_replace
