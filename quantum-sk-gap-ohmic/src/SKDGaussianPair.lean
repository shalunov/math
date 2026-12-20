module
public import SKDCost
public import SKDSwap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {ω : Measure GramPoint} [IsProbabilityMeasure ω] {Y : P → GramPoint → ℝ}
variable {b c : GramPoint}

def scanConstant (β : ℝ) := Real.exp (β^2) * (6 * Real.exp (8*β^2))

omit [IsProbabilityMeasure μ] in
theorem point_normal (u : Measurable (Function.uncurry Y)) (v : admissiblePoint hb b)
    (h : μ.map (fun g => Y g b) = scaledNormal β ‖b.1‖) {t : ℝ} (l : |t| ≤ 4) :
    Integrable (fun g => Real.exp (t * |Y g b|)) μ ∧
      (∫ g, Real.exp (t * |Y g b|) ∂μ) ≤ 2 * Real.exp (8*β^2) := by
  apply normal_laplace_scaled (u.comp (measurable_id.prodMk measurable_const)) h
  rw [abs_mul,abs_norm]
  exact (mul_le_of_le_one_left (abs_nonneg _) v.1).trans l

theorem field_mass_control (hg : 0 ≤ Γ) (h : fieldMarginals hb ω μ Y) :
    Integrable (Function.uncurry (rowW Γ hb Y)) (μ.prod ω) ∧
    ∀ᵐ g ∂μ, usableWeight ω (rowW Γ hb Y g) := by
  have e := rowW_meas hg hb h.1
  have t : Integrable (Function.uncurry (rowW Γ hb Y)) (μ.prod ω) := by
    apply (swap_upper (μ:=μ) (ν₀:=ω) (B:=Real.exp (β^2/2)*(2*Real.exp (8*β^2))) e ?_).1
    filter_upwards [h.2.1] with b a
    have r := point_normal h.1 a.1 a.2 (t:=1) (by norm_num)
    simp only [one_mul] at r
    have q (g : P) : rowW Γ hb Y g b ≤ Real.exp (β^2/2) * Real.exp |Y g b| := by
      rw [← Real.exp_add]
      exact cavity_weight_max hg hb a.1.2.1 (sq_nonneg _) _
    have z := (r.1.const_mul (Real.exp (β^2/2))).mono'
      (f:=fun g => rowW Γ hb Y g b)
      (e.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun g => by rw [Real.norm_eq_abs,abs_of_pos (rowW_pos hg hb ..)]; exact q g)
    refine ⟨fun _ => (rowW_pos hg hb ..).le,z,(integral_mono z (r.1.const_mul _) q).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left r.2 (Real.exp_pos _).le
  refine ⟨t,?_⟩
  filter_upwards [t.prod_right_ae] with g v
  exact ⟨e.comp (measurable_const.prodMk measurable_id),v,
    h.2.1.mono fun _ m => cavity_weight_one hg hb m.1.2.2 _⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ω] in
theorem charge_integral (hg : 0 ≤ Γ) (h : fieldMarginals hb ω μ Y)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᵐ b ∂ω, ∀ᵐ c ∂ω.restrict (Metric.ball b ε),
      Integrable (fun g => pairCharge Γ hb Y g b c) μ ∧
      (∫ g, pairCharge Γ hb Y g b c ∂μ) ≤ ε * scanConstant β := by
  filter_upwards [h.2.1,h.2.2] with b B D
  filter_upwards [ae_restrict_of_ae h.2.1,ae_restrict_of_ae D,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with c C f v
  have a := point_normal h.1 B.1 B.2 (t:=3) (by norm_num)
  have d := point_normal h.1 C.1 C.2 (t:=3) (by norm_num)
  have m (x : GramPoint) : Measurable (fun g => Y g x) :=
    h.1.comp (measurable_id.prodMk measurable_const)
  have w : |dist b.1 c.1 * (3/ε)| ≤ 4 := by
    rw [abs_of_nonneg (by positivity),← mul_div_assoc,div_le_iff₀ e]
    rw [Metric.mem_ball,dist_comm,Prod.dist_eq,max_lt_iff] at v
    linarith [v.1]
  have r := normal_laplace_scaled ((m b).sub (m c)) f w
  have j := (((a.1.add d.1).add r.1).const_mul (ε * Real.exp (β^2)))
  have M : Measurable (fun g => pairCharge Γ hb Y g b c) :=
    (charge_meas hg hb h.1).comp (measurable_id.prodMk (measurable_const (a:=(b,c))))
  have i := j.mono' M.aestronglyMeasurable (.of_forall fun g => by
    rw [Real.norm_eq_abs,abs_of_nonneg (charge_nonneg hg hb ..)]
    exact charge_bound hg hb Y g B.1 C.1 e)
  refine ⟨i,(integral_mono i j (fun g => charge_bound hg hb Y g B.1 C.1 e)).trans ?_⟩
  rw [integral_const_mul,integral_add' (a.1.add d.1) r.1,integral_add' a.1 d.1,scanConstant,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [a.2,d.2,r.2]) (by positivity)

-- REPORTS
end SK
end
end
#check SK.point_normal
#print axioms SK.point_normal
#check SK.field_mass_control
#print axioms SK.field_mass_control
#check SK.charge_integral
#print axioms SK.charge_integral
