module
public import SKMotion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
variable {Γ β : ℝ} {k l : ℕ}

theorem two_scales {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {F : ℝ → ℕ → ℝ} {G : ℝ → ℝ}
    (h : ∀ t > 0, ∀ n : ℕ, 0 < n → f n ≤ F t n)
    (ht : ∀ t > 0, Tendsto (F t) atTop (𝓝 (G t)))
    (hg : Tendsto G atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ hm => Eventually.of_forall fun n => hm.trans_le (hf n)
  · intro a ha
    obtain ⟨t,b,c⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (hg.eventually (gt_mem_nhds ha))).exists
    filter_upwards [eventually_gt_atTop 0,(ht t b).eventually (gt_mem_nhds c)] with n hn g
    exact (h t b n hn).trans_lt g

theorem microscopic_motion (hg : 0 ≤ Γ) (hb : 0 < β) (a : ∀ n, LocalWord n k) :
    Tendsto (fun n => sqAvg Γ β (a n).next) atTop (𝓝 0) := by
  let D := fixedBound Γ β (k+2+(k+2))
  let C := exchangeCost Γ β (k+(k+1))
  refine two_scales (fun n => sq_mean_nn hg hb.le _) (G := fun t => (t^2)⁻¹ * D)
    (F := fun t n => (β⁻¹+t) * (C/n) + (t^2)⁻¹ * D)
    (fun t ht n hn => motion_estimate hn hg hb (a n) ht) ?_ ?_
  · intro t _
    have z : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [mul_zero,zero_add] using
      (z.const_mul (β⁻¹+t)).add_const ((t^2)⁻¹ * D)
  · simpa only [inv_pow,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).mul_const D)

theorem moving_right (hg : 0 ≤ Γ) (hb : 0 < β) (a : ∀ n, LocalWord n k)
    (b : ∀ n, LocalWord n l) :
    Tendsto (fun n => prodAvg Γ β (a n) (b n).next) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let D := fixedBound Γ β (k+k)
  refine two_scales (fun _ => norm_nonneg _) (G := fun t => t⁻¹ * D)
    (F := fun t n => t⁻¹ * D + (t⁻¹)⁻¹ * sqAvg Γ β (b n).next) ?_ ?_ ?_
  · intro t ht n hn
    refine (prod_young hg hb.le _ _ (inv_pos.mpr ht)).trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      (prod_bound hn hg hb.le (a n).dag.dag (a n).dag)) (by positivity)
  · intro t _
    simpa only [mul_zero,add_zero] using
      (((microscopic_motion hg hb b).const_mul (t⁻¹)⁻¹).const_add (t⁻¹*D))
  · simpa only [zero_mul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const D

theorem moving_left (hg : 0 ≤ Γ) (hb : 0 < β) (a : ∀ n, LocalWord n k)
    (b : ∀ n, LocalWord n l) :
    Tendsto (fun n => prodAvg Γ β (a n).next (b n)) atTop (𝓝 0) := by
  have r := moving_right hg hb b a
  have d : Tendsto (fun n => prodAvg Γ β (a n).next (b n) -
      prodAvg Γ β (b n) (a n).next) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := exchangeCost Γ β (k+1+l))).div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ => norm_nonneg _)
      (by filter_upwards [eventually_gt_atTop 0] with n hn;exact avg_comm hn hg hb.le _ _)
  simpa only [sub_add_cancel,zero_add] using d.add r

-- REPORTS
end SK
end
end
#check SK.two_scales
#print axioms SK.two_scales
#check SK.microscopic_motion
#print axioms SK.microscopic_motion
#check SK.moving_right
#print axioms SK.moving_right
#check SK.moving_left
#print axioms SK.moving_left
