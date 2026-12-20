module
public import SKTEven

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def jetError (h : ℝ) := h^2*(1/2+|h|)

def heatJet (F : ℝ → ℝ) (x u : ℝ) :=
  |u| ≤ 1 ∧ ∀ h : ℝ, |h| ≤ 1 →
    u*h ≤ F (x+h)-F x ∧ Real.exp (F (x+h)-F x) ≤ 1 + u*h + jetError h

def heatSmooth (F : ℝ → ℝ) := ∀ x, heatJet F x (deriv F x)

theorem exp_jet (a : |u| ≤ 1) (b : |t| ≤ 1) :
    Real.exp (u*t) ≤ 1 + u*t + jetError t := by
  have j : |u*t| ≤ |t| := by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) a
  have v := Real.exp_bound (j.trans b) (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ,Nat.factorial] at v
  have h := (le_abs_self _).trans v
  have v₂ := pow_le_pow_left₀ (abs_nonneg _) j 2
  have v₃ := pow_le_pow_left₀ (abs_nonneg _) j 3
  rw [sq_abs,sq_abs] at v₂
  rw [abs_mul] at v₃
  unfold jetError
  nlinarith [pow_nonneg (abs_nonneg t) 3,show |t|^3 = t^2 * |t| by rw [pow_succ,sq_abs]]

theorem jet_secant {x h : ℝ} (a : heatJet F x u) (e : |h| ≤ 1) :
    0 ≤ F (x+h)-F x-u*h ∧ F (x+h)-F x-u*h ≤ jetError h := by
  have j := a.2 h e
  exact ⟨sub_nonneg.mpr j.1,by linarith [(Real.add_one_le_exp _).trans j.2]⟩

theorem jet_near : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ |h| ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (show ∀ᶠ h : ℝ in 𝓝 0, |h| < 1 from
        (continuousAt_id.abs.eventually (gt_mem_nhds (by simp : |id (0:ℝ)| < 1))))] with h a b
  exact ⟨a,b.le⟩

theorem jet_slope {x : ℝ} (a : heatJet F x u) :
    HasDerivAt F u x := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_dist_tendsto_zero]
  have g : Tendsto (fun h : ℝ => |h| * (1/2+|h|)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun h : ℝ => |h| * (1/2+|h|)) by fun_prop).continuousWithinAt
      (x:=0) (s:={0}ᶜ)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ g
  filter_upwards [jet_near] with h a'
  have j := jet_secant a a'.2
  rw [Real.dist_eq,smul_eq_mul,← div_eq_inv_mul,show (F (x+h)-F x)/h-u = (F (x+h)-F x-u*h)/h by rw [sub_div _ (u*h),mul_div_cancel_right₀ _ a'.1],abs_div,
    abs_of_nonneg j.1,div_le_iff₀ (abs_pos.mpr a'.1)]
  exact j.2.trans_eq (by unfold jetError;rw [mul_right_comm |h|,←sq,sq_abs])

-- REPORTS
end SK
end
end
#check SK.exp_jet
#print axioms SK.exp_jet
#check SK.jet_secant
#print axioms SK.jet_secant
#check SK.jet_near
#print axioms SK.jet_near
#check SK.jet_slope
#print axioms SK.jet_slope
