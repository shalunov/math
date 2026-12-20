module
public import SKCenteredTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def touchLoss (Γ β : ℝ) (K D : Kern) (g : Sample n) :=
  samplePressure Γ β 1 0 g K -
    contactValue β (samplePressure Γ β 1 (-(β^2/4)) g) K D

theorem loss_meas (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (n : ℕ) :
    Measurable (touchLoss Γ β K D (n:=n)) :=
  ((volume_meas hg hb n 1 0 K).log.div_const _).sub
    (((volume_meas hg hb n 1 _ _).log.div_const _).sub measurable_const)

theorem loss_int (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (n : ℕ) :
    Integrable (touchLoss Γ β K D) (disorder n) :=
  (pressure_int hg hb n 1 0 K).sub ((pressure_int hg hb n 1 _ _).sub (integrable_const _))

theorem loss_bound (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (hn : 0 < n) :
    EdgeBound (touchLoss Γ β K D (n:=n)) (2*(β / Real.sqrt (2*n) / n)) := by
  intro x y i u
  unfold touchLoss contactValue
  rw [sub_sub_sub_comm,sub_sub_sub_cancel_right,two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (edge_pressure hg hb hn 0 K x y i u)
    (edge_pressure hg hb hn _ _ x y i u))

theorem loss_zero (hg : 0 ≤ Γ) (hb : 0 < β) (d : D ∈ optimizerSet β (physicalF Γ β) K) :
    Tendsto (fun n => ∫ g, touchLoss Γ β K D g ∂disorder n) atTop (𝓝 0) := by
  have h := physicalF_exact hg hb
  have t := (marked_pressure_limit hg hb h K).sub (pass_contact h K D)
  change contactValue β (physicalF Γ β) K D = _ at d
  rw [d,sub_self] at t
  refine t.congr (fun n => ?_)
  unfold touchLoss contactValue
  rw [integral_sub (g:=fun g => samplePressure Γ β 1 (-(β^2/4)) g (shiftedMark (β^2/4) K D) - β^2/4 * ‖D‖^2) (pressure_int hg hb ..) ((pressure_int hg hb ..).sub (integrable_const _)),
    integral_sub (pressure_int hg hb ..) (integrable_const _)]
  simp [physicalPressure,correctedPressure,quenched]

theorem ratio_exp (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (hn : 0 < n) (g : Sample n) :
    bathRatio Γ β K D g = Real.exp (-(n * touchLoss Γ β K D g)) := by
  rw [bathRatio,touched_exp hg hb hn,markedZ,touchLoss,mul_sub,neg_sub,Real.exp_sub]
  congr 1
  rw [samplePressure,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.exp_log (volume_pos hg hb ..)]

def badRatio (Γ β δ : ℝ) (K D : Kern) (n : ℕ) :=
  {g : Sample n | δ ≤ touchLoss Γ β K D g}

theorem contact_rate (hg : 0 ≤ Γ) (hb : 0 < β) (d : D ∈ optimizerSet β (physicalF Γ β) K)
    (hd : 0 < δ) :
    ∀ᶠ n in atTop, (disorder n).real (badRatio Γ β δ K D n) ≤
      Real.exp (-(n*(δ^2/(32*β^2)))) := by
  filter_upwards [eventually_gt_atTop 0,(loss_zero hg hb d).eventually
    (gt_mem_nhds (show 0 < δ/2 by positivity))] with n hn w
  have t : 0 < n*δ/(8*β^2) := by positivity
  have u := upper_deviation (loss_meas hg hb K D n) (loss_int hg hb K D n)
    (loss_bound hg hb K D hn) t (δ/2)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (u.trans_eq ?_)
  · intro g a
    change δ ≤ touchLoss Γ β K D g at a
    exact show δ/2 ≤ touchLoss Γ β K D g - ∫ x, touchLoss Γ β K D x ∂disorder n by linarith
  congr 1
  rw [abs_of_pos t,mul_pow _ (2*_),mul_pow (2:ℝ) (_/_),div_pow,div_pow,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

-- REPORTS
end SK
end
end
#check SK.loss_meas
#print axioms SK.loss_meas
#check SK.loss_int
#print axioms SK.loss_int
#check SK.loss_bound
#print axioms SK.loss_bound
#check SK.loss_zero
#print axioms SK.loss_zero
#check SK.ratio_exp
#print axioms SK.ratio_exp
#check SK.contact_rate
#print axioms SK.contact_rate
