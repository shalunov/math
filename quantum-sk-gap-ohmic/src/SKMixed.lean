module
public import SKBondIBP

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
theorem mixed_snoc (e : Pair n) (es : List (Pair n)) (f : Bonds n → ℂ) :
    mixed (es ++ [e]) f = dB e (mixed es f) := by
  induction es generalizing f with
  | nil => rfl
  | cons a es ih => simp only [List.cons_append,mixed,ih]

theorem deriv_meas (e : Pair n) {f : Bonds n → ℂ} (hf : Measurable f)
    (df : ∀ J, HasDerivAt (fun t => f (shiftJ J e t)) (dB e f J) 0) :
    Measurable (dB e f) := by
  let u := fun k : ℕ => (1 : ℝ) / (k+1)
  have hu : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => by change u k ≠ 0;unfold u;positivity⟩
  refine measurable_of_tendsto_metrizable (f := fun k J =>
    (u k)⁻¹ • (f (shiftJ J e (0+u k)) - f (shiftJ J e 0))) ?_ ?_
  · have a (t : ℝ) : Measurable (fun J : Bonds n => shiftJ J e t) := by
      apply measurable_pi_lambda
      intro i
      exact (measurable_pi_apply i).add measurable_const
    intro k
    exact (show Measurable (fun _ : Bonds n => (u k)⁻¹) from measurable_const).smul
      ((hf.comp (a (0+u k))).sub (hf.comp (a 0)))
  · exact tendsto_pi_nhds.mpr fun J =>
      (hasDerivAt_iff_tendsto_slope_zero.mp (df J)).comp hu

theorem sk_cont (Γ β : ℝ) (A : Mat (Cube n)) : Continuous (skTrace Γ β A) := by
  unfold skTrace rho
  simp_rw [gibbs_formula]
  have he := energy_cont (n := n) Γ (-β)
  have hn (J : Bonds n) : trace (energyExp (ham (potential J) Γ) (-β)) ≠ 0 := by
    rw [Z_trace (basis _ _)];exact Complex.ofReal_ne_zero.mpr (partition_pos _ _).ne'
  exact (((he.matrix_trace.inv₀ hn).smul he).mul continuous_const).matrix_trace

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) {A : Mat (Cube n)} (ha : stringUnit A)
include hg hb ha

theorem mixed_meas (es : List (Pair n)) : Measurable (mixed es (skTrace Γ β A)) := by
  induction es using List.reverseRecOn with
  | nil => exact (sk_cont Γ β A).measurable
  | append_singleton es e ih =>
    rw [mixed_snoc]
    exact deriv_meas _ ih (fun J => (microscopic_slots hg hb ha es J).2 e)

theorem mixed_lp (es : List (Pair n)) : MemLp (mixed es (skTrace Γ β A)) 2 (bondLaw n) :=
  MemLp.of_bound (mixed_meas hg hb ha es).aestronglyMeasurable _
    (Eventually.of_forall fun J => (microscopic_slots hg hb ha es J).1)

theorem product_int (ps es : List (Pair n)) :
    Integrable (fun J => monom J ps * mixed es (skTrace Γ β A) J) (bondLaw n) :=
  (monom_lp ps 2 (by norm_num)).integrable_mul (mixed_lp hg hb ha es)

-- REPORTS
end SK
end
end
#check SK.mixed_snoc
#print axioms SK.mixed_snoc
#check SK.deriv_meas
#print axioms SK.deriv_meas
#check SK.sk_cont
#print axioms SK.sk_cont
#check SK.mixed_meas
#print axioms SK.mixed_meas
#check SK.mixed_lp
#print axioms SK.mixed_lp
#check SK.product_int
#print axioms SK.product_int
