module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKDSuccessor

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
theorem summable_hits {F : ℕ → P → ℝ} (b : ∀ n, Tame (F n))
    (v : ∀ n x, 0 ≤ F n x) (w : Summable fun n => ∫ x, F n x ∂μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
  let H := fun (n : ℕ) x => ENNReal.ofReal (F n x)
  have m (n : ℕ) : Measurable (H n) := (b n).1.ennreal_ofReal
  have h : (∫⁻ x, ∑' n, H n x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (m n).aemeasurable)]
    have e (n : ℕ) : (∫⁻ x, H n x ∂μ) = ENNReal.ofReal (∫ x, F n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (tame_int (b n)) (.of_forall (v n))).symm
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (v n)) w]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum m) h] with x a
  have e := ENNReal.summable_toReal a.ne
  simpa only [H,ENNReal.toReal_ofReal (v _ x)] using e.tendsto_atTop_zero

theorem kernel_tame (κ : Kernel T P) [IsMarkovKernel κ] {H : T × P → ℝ}
    (t : Tame H) : Tame (fun a => ∫ b, H (a,b) ∂κ a) := by
  obtain ⟨m,B,h⟩ := t
  refine ⟨(m.stronglyMeasurable.integral_kernel_prod_right' (κ:=κ)).measurable,B,fun x => ?_⟩
  have k : Tame (fun y => H (x,y)) := ⟨m.comp (measurable_const.prodMk measurable_id),B,fun _ => h _⟩
  exact (abs_integral_le_integral_abs ..).trans ((integral_mono (tame_int k).abs
    (integrable_const B) (fun y => h (x,y))).trans_eq (by simp))

def searchError (T : Type) (Y : P → GramPoint → ℝ) (j i n : ℕ) (z : Reach T P) :=
  incCost Y z.1.2 (z.2 j) (z.2 (localIndex j i n z.2))

variable {ξ : Measure T} [IsProbabilityMeasure ξ] {κ : Kernel T GramPoint} [IsMarkovKernel κ]
variable {Y : P → GramPoint → ℝ}
theorem search_error_tame (T : Type) [MeasurableSpace T] (h : Measurable (Function.uncurry Y))
    (j i n : ℕ) : Tame (searchError T Y j i n) := by
  have k : Measurable (fun z : GramSample => z (localIndex j i n z)) :=
    variable_eval (K:=fun k z => z k) (local_meas j i n) (fun k => measurable_pi_apply k)
  have e : Measurable (fun z : Reach T P => z.1.2) := measurable_snd.comp measurable_fst
  refine ⟨measurable_const.min ((h.comp (e.prodMk ((measurable_pi_apply j).comp measurable_snd))).sub
    (h.comp (e.prodMk (k.comp measurable_snd)))).abs,1,fun x => ?_⟩
  rw [searchError,abs_of_nonneg (cost_bound ..).1]
  exact (cost_bound ..).2

theorem search_L1 (hg : 0 ≤ Γ) (h : Measurable (Function.uncurry Y))
    (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y) (j i n : ℕ) :
    (∫ z, searchError T Y j i n z ∂successorMeasure hg hb ξ μ κ h) ≤
      shrinkPin n * scanConstant β := by
  let K := streamKernel (drawnKernel hg hb κ h)
  have b := search_error_tame T h j i n
  have t := kernel_tame K b
  have c := tame_int (μ:=successorMeasure hg hb ξ μ κ h) b
  unfold successorMeasure at c ⊢
  rw [Measure.integral_compProd c,integral_prod _ (tame_int t)]
  refine integrate_upper (B:=shrinkPin n * scanConstant β) (mul_nonneg (shrinkPin_pos n).le (by unfold scanConstant; positivity)) ?_
  filter_upwards [v] with a f
  obtain ⟨w,r⟩ := charge_average_bound hg f (shrinkPin_pos n)
  have m := tame_int (μ:=μ) (pair_tame (r:=fun g => (a,g)) t (measurable_const.prodMk measurable_id))
  refine le_trans (integral_mono_ae m w.integral_prod_left ?_) r
  filter_upwards [(field_mass_control hg f).2,w.prod_right_ae] with g u y
  have e : drawnKernel hg hb κ h (a,g) = weightedDraw (κ a) (rowW Γ hb Y g) :=
    tilted_on_valid (κ:=unshifted κ P) (W:=fun z => rowW Γ hb Y z.2) _ _ u
  have q := fixed_weight_hit_bound hg hb h g u j i n y
  change (∫ z, incCost Y g (z j) (z (localIndex j i n z))
    ∂Measure.infinitePi (fun _ : ℕ => drawnKernel hg hb κ h (a,g))) ≤ _
  rw [e]
  exact q

-- REPORTS
end SK
end
end
#check SK.summable_hits
#print axioms SK.summable_hits
#check SK.kernel_tame
#print axioms SK.kernel_tame
#check SK.search_error_tame
#print axioms SK.search_error_tame
#check SK.search_L1
#print axioms SK.search_L1
