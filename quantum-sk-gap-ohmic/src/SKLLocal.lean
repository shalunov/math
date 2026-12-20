module
public import SKLWeak

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
open ScalarCascade
variable {Γ β s q t u v a b m δ C : ℝ} {D : Kern} {hg : 0 < Γ} {hb : 0 < β}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
variable {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
variable {μ ν : Measure ℝ} {F : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → Measure ℝ}

def lDiff (z t : ℂ) (x : ℝ) := ‖Complex.exp (z*x) - Complex.exp (t*x)‖

theorem l_diff_zero (v u C : ℝ) (z : ℂ) :
    Tendsto (fun t => ∫ x, lDiff z t x ∂lBase v u C) (𝓝 z) (𝓝 0) := by
  let b (x : ℝ) := Real.exp ((z.re+1)*x) + Real.exp ((z.re-1)*x)
  have i : Integrable b (lBase v u C) := (l_base_exp _ _ _ _).add (l_base_exp _ _ _ _)
  have d (t : ℂ) (h : t.re ∈ Ioo (z.re-1) (z.re+1)) (x : ℝ) :
      ‖Complex.exp (t*x)‖ ≤ b x := by
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rcases le_total 0 x with hx|hx
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.2.le hx))
        (Real.exp_pos _).le
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h.1.le hx))
  have l : ∀ᶠ t : ℂ in 𝓝 z, t.re ∈ Ioo (z.re-1) (z.re+1) :=
    Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have a := tendsto_integral_filter_of_dominated_convergence (μ:=lBase v u C)
    (F:=lDiff z) (f:=fun _ => (0:ℝ)) (l:=𝓝 z) (fun x => b x + b x)
    (Eventually.of_forall fun _ => by unfold lDiff;fun_prop)
    (by
      filter_upwards [l] with t ht
      apply Eventually.of_forall
      intro x
      rw [lDiff,Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (d z ⟨by linarith,by linarith⟩ x) (d t ht x)))
    (i.add i) (by
      apply Eventually.of_forall
      intro x
      simpa [lDiff] using (show Continuous (fun t => lDiff z t x) by unfold lDiff;fun_prop).tendsto z)
  simpa using a

theorem l_joint {ι : Type} {G : Filter ι} {j : ι → ℕ} {y : ι → ℂ} {z : ℂ}
    (p : ∀ᶠ k in F, P k ≤ lBase v u C) (n : ν ≤ lBase v u C)
    (t : LapTest P ν (lBase v u C) F) (a : Tendsto j G F) (b : Tendsto y G (𝓝 z)) :
    Tendsto (fun k => complexMGF id (P (j k)) (y k)) G (𝓝 (complexMGF id ν z)) := by
  apply ((l_point p n t z).comp a).congr_dist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((l_diff_zero v u C z).comp b) (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [a.eventually p] with k hk
  change dist (complexMGF id (P (j k)) z) (complexMGF id (P (j k)) (y k)) ≤
    ∫ x, lDiff z (y k) x ∂lBase v u C
  rw [dist_eq_norm,complexMGF,complexMGF]
  simp only [id_eq]
  rw [← integral_sub (l_ci hk z) (l_ci hk _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_measure hk (Eventually.of_forall fun _ => norm_nonneg _)
    ((l_ci le_rfl z).sub (l_ci le_rfl (y k))).norm

theorem l_local (p : ∀ᶠ k in F, P k ≤ lBase v u C) (n : ν ≤ lBase v u C)
    (t : LapTest P ν (lBase v u C) F) :
    TendstoLocallyUniformly (fun k => complexMGF id (P k)) (complexMGF id ν) F := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  have e := (l_entire n z (mem_univ z)).continuousAt.tendsto
  exact ((e.comp tendsto_snd).prodMk_nhds (l_joint p n t tendsto_fst tendsto_snd)).mono_right
    (nhds_le_uniformity _)

theorem l_real_joint {ι : Type} {G : Filter ι} {j : ι → ℕ} {y : ι → ℝ}
    (p : ∀ᶠ k in F, P k ≤ lBase v u C) (n : ν ≤ lBase v u C)
    (t : LapTest P ν (lBase v u C) F) (a : Tendsto j G F) (b : Tendsto y G (𝓝 m)) :
    Tendsto (fun k => mgf id (P (j k)) (y k)) G (𝓝 (mgf id ν m)) := by
  have g := l_joint p n t a ((Complex.continuous_ofReal.tendsto m).comp b)
  simpa [Function.comp_def,complexMGF_ofReal] using (Complex.continuous_re.tendsto _).comp g

-- REPORTS
end SK
end
end
#check SK.l_diff_zero
#print axioms SK.l_diff_zero
#check SK.l_joint
#print axioms SK.l_joint
#check SK.l_local
#print axioms SK.l_local
#check SK.l_real_joint
#print axioms SK.l_real_joint
