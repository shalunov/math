module
public import SKTelegraph

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
def mesh (Γ β t : ℝ) (k : ℕ) (g : Sample n) : ℂ :=
  ((∑ p, prob g Γ β t k p * overlap p.1 p.2 : ℝ) : ℂ)

def lag (Γ β t : ℝ) (g : Sample n) : ℂ :=
  ∫ x, kms β t x ∂response g Γ β

theorem measurable_energy (x : Cube n) : Measurable (fun g : Sample n => energy g x) := by
  unfold energy
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply i).mul measurable_const)

theorem measurable_link (Γ β h : ℝ) (k : ℕ) (x y : Cube n) :
    Measurable (fun g : Sample n => link (edge g Γ β h) k x y) := by
  induction k generalizing x with
  | zero =>
    change Measurable (fun _ : Sample n => ∑ _z : Fin 0 → Cube n, if x = y then (1 : ℝ) else 0)
    exact measurable_const
  | succ k ih =>
    simp only [link_succ]
    exact Finset.measurable_fun_sum _ fun i _ =>
      (((measurable_const.mul (measurable_const.mul (measurable_energy x))).exp).mul
        measurable_const).mul (ih i)

theorem measurable_mesh (n : ℕ) (Γ β t : ℝ) (k : ℕ) :
    Measurable (mesh (n := n) Γ β t k) := by
  have u (p : Cube n × Cube n) : Measurable (fun g : Sample n => loop g Γ β t k p) :=
    (measurable_link Γ (β-t) _ k p.1 p.2).mul (measurable_link Γ t _ k p.2 p.1)
  have v : Measurable (fun g : Sample n => mass g Γ β t k) :=
    Finset.measurable_fun_sum _ fun p _ => u p
  exact Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_fun_sum _ fun p _ => ((u p).div v).mul measurable_const)

theorem overlap_le (hn : 0 < n) (x y : Cube n) : |overlap x y| ≤ 1 := by
  unfold overlap
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (z : Cube n) (i : Fin n) : |s z i| = 1 := by unfold s; split <;> simp
  simp [abs_mul,hs]

theorem mesh_bound (hn : 0 < n) (g : Sample n) {Γ β t : ℝ} (ha : 0 ≤ Γ)
    (ht : 0 ≤ t) (hu : t ≤ β) (k : ℕ) : ‖mesh Γ β t k g‖ ≤ 1 := by
  obtain ⟨u,v⟩ := probability g ha ht hu k
  unfold mesh
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ v.le
  exact sum_le_sum fun p _ => by
    rw [abs_mul,abs_of_nonneg (u p)]
    exact mul_le_of_le_one_right (u p) (overlap_le hn _ _)

theorem sample_lag (hn : 0 < n) {Γ β t : ℝ} (ha : 0 < Γ) (ht : 0 ≤ t) (hu : t ≤ β) :
    Measurable (lag (n := n) Γ β t) ∧
    (∀ g : Sample n, ‖lag Γ β t g‖ ≤ 1) ∧ Integrable (lag Γ β t) (disorder n) ∧
    Tendsto (fun k => ∫ g, mesh Γ β t k g ∂disorder n)
      atTop (𝓝 (∫ g, lag Γ β t g ∂disorder n)) := by
  have lim (g : Sample n) : Tendsto (fun k => mesh Γ β t k g) atTop (𝓝 (lag Γ β t g)) :=
    loop_to_spectrum hn g ha β t
  have m := measurable_of_tendsto_metrizable (measurable_mesh n Γ β t)
    (tendsto_pi_nhds.mpr lim)
  have b (g : Sample n) : ‖lag Γ β t g‖ ≤ 1 :=
    le_of_tendsto (lim g).norm (Eventually.of_forall (mesh_bound hn g ha.le ht hu))
  refine ⟨m,b,Integrable.of_bound m.aestronglyMeasurable 1 (ae_of_all _ b),?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (measurable_mesh n Γ β t k).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun g => mesh_bound hn g ha.le ht hu k) (ae_of_all _ lim)

end SK
end
end

#check SK.measurable_energy
#print axioms SK.measurable_energy
#check SK.measurable_link
#print axioms SK.measurable_link
#check SK.measurable_mesh
#print axioms SK.measurable_mesh
#check SK.overlap_le
#print axioms SK.overlap_le
#check SK.mesh_bound
#print axioms SK.mesh_bound
#check SK.sample_lag
#print axioms SK.sample_lag
