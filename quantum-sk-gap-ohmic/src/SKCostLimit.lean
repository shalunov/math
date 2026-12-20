module
public import SKParameterEdge

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

def scoreWidth (n k : ℕ) (β γ : ℝ) :=
  Real.sqrt ((2 + 2 * (β^2+5) * Real.sqrt n) / powerScale n k γ ^ 2)

theorem width_zero (h : 1/4 < γ) (β : ℝ) (k : ℕ) :
    Tendsto (fun n => scoreWidth n k β γ) atTop (𝓝 0) := by
  have s := ((tendsto_rpow_neg_atTop (show 0 < 2*γ by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul 2
  have w := ((tendsto_rpow_neg_atTop (show 0 < 2*γ-1/2 by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul (2*(β^2+5))
  have z := ((s.add w).div_const (((1/2:ℝ)^(k+1))^2)).sqrt
  simp only [Function.comp_apply,mul_zero,add_zero,zero_div,Real.sqrt_zero] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (0:ℝ) < n := by positivity
  unfold scoreWidth powerScale
  rw [Real.rpow_neg p.le,show -(2*γ-1/2)=1/2-γ*↑(2:ℕ) by push_cast;ring,
    Real.rpow_sub p,show 2*γ=γ*↑(2:ℕ) by push_cast;ring,Real.rpow_mul_natCast p.le,
    Real.sqrt_eq_rpow (n:ℝ)]
  congr 1
  ring

def selectionCost (Γ β γ : ℝ) (X : Kern) (k n : ℕ) :=
  scoreCost n k Γ β γ X (scoreWidth n k β γ)

theorem cost_average (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (X : Kern) (k : ℕ) :
    Tendsto (fun n => ∫ a, selectionCost Γ β γ X k n a ∂boxLaw) atTop (𝓝 0) := by
  have z := width_zero h.1 β k
  have u := z.const_mul 20
  rw [mul_zero] at u
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg_of_ae
    (score_cost_int hg hb n k γ X _).2) ?_ u
  filter_upwards [eventually_gt_atTop 0,z.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn t
  let d := scoreWidth n k β γ
  let f := scoreCost n k Γ β γ X d
  have r := refresh_parameter k
  have i : Integrable f boxLaw := (score_cost_int hg hb n k γ X d).1
  have j := i.1
  rw [← r.map_eq] at j
  have m := r.integrable_comp_of_integrable i
  have l : (∫ a, f a ∂boxLaw) = ∫ y, (f ∘ refreshParam k) y ∂boxLaw.prod boxSide := by
    simpa only [r.map_eq,Function.comp_apply] using integral_map r.measurable.aemeasurable j
  have g : 0 < powerScale n k γ := by unfold powerScale;positivity
  have p : 0 < d := by unfold d scoreWidth;positivity
  have b : 2 + 2*(β^2+5)*Real.sqrt n ≤ powerScale n k γ ^ 2 * d^2 := by
    unfold d scoreWidth
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  change (∫ a, f a ∂boxLaw) ≤ 20*d
  rw [l,integral_prod _ m]
  refine (integral_mono_ae m.integral_prod_left (integrable_const (20*d)) ?_).trans (by simp)
  filter_upwards [box_support,m.prod_right_ae] with a ha w
  exact cost_slice hg hb hn h.2.le ha X k p t.le b w

-- REPORTS
end SK
end
end
#check SK.width_zero
#print axioms SK.width_zero
#check SK.cost_average
#print axioms SK.cost_average
