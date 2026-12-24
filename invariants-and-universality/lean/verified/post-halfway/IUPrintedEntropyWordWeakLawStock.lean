module
public import IUPrintedEntropyWordChebyshevStock
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

omit [MeasurableSpace X] in
theorem wordMean_nonneg {n : ℕ} {f : X→ℝ} (h : ∀ x, 0≤f x) (x : Fin n→X) :
    0 ≤ wordMean f x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => h _) (Nat.cast_nonneg n)

omit [MeasurableSpace X] in
theorem wordMean_add {n : ℕ} (f g : X→ℝ) (x : Fin n→X) :
    wordMean (fun a => f a+g a) x = wordMean f x+wordMean g x := by
  simp only [wordMean,wordSum,Finset.sum_add_distrib,add_div]

theorem wordMean_integral {n : ℕ} (hn : 0<n) {f : X→ℝ} (hf : Measurable f)
    (hi : Integrable f π) :
    ∫ x : Fin n→X, wordMean f x ∂fixedWordMeasure π n = ∫ a, f a ∂π := by
  unfold wordMean
  rw [integral_div,wordIntegral_sum π hf hi]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

theorem wordMean_integrable {n : ℕ} {f : X→ℝ} (hi : Integrable f π) :
    Integrable (wordMean (n:=n) f) (fixedWordMeasure π n) := by
  have he (i : Fin n) : Integrable (fun x : Fin n→X => f (x i)) (fixedWordMeasure π n) :=
    (fixedWordMeasure_eval_preserving π i).integrable_comp_of_integrable hi
  exact (integrable_finsetSum _ (fun i _ => he i)).div_const _

theorem wordMean_measurable {n : ℕ} {f : X→ℝ} (hf : Measurable f) :
    Measurable (wordMean (n:=n) f) :=
  (wordSum_measurable hf).div_const _

omit [IsProbabilityMeasure π] in
theorem truncatedTailMean_tendsto_zero {f : X→ℝ} (hf : Measurable f)
    (hi : Integrable f π) (h0 : ∀ x, 0≤f x) :
    Tendsto (fun R : ℕ => ∫ x, (f x-min (f x) (R:ℝ)) ∂π) atTop (𝓝 0) := by
  let g (R : ℕ) (x : X) := f x-min (f x) (R:ℝ)
  have hg (R : ℕ) : Measurable (g R) := hf.sub (hf.min measurable_const)
  have hbd (R : ℕ) (x : X) : ‖g R x‖ ≤ f x := by
    have hp : 0 ≤ g R x := sub_nonneg.mpr (min_le_left _ _)
    change |g R x| ≤ f x
    rw [abs_of_nonneg hp]
    exact sub_le_self _ (le_min (h0 x) (Nat.cast_nonneg R))
  have hlim (x : X) : Tendsto (fun R : ℕ => g R x) atTop (𝓝 (0:ℝ)) := by
    obtain ⟨N,hN⟩ := exists_nat_gt (f x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact Eq.symm (sub_eq_zero.mpr (min_eq_left (hN.le.trans (Nat.cast_le.mpr hn))).symm)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F:=g) (f:=fun _ => (0:ℝ)) f (fun R => (hg R).aestronglyMeasurable) hi
    (fun R => Eventually.of_forall (hbd R)) (Eventually.of_forall hlim)

/-- Weak law for actual finite-word probability measures, for all nonnegative
integrable real scores on an arbitrary measurable probability space. -/
theorem wordMean_bad_event_of_integrable_nonneg {f : X→ℝ} (hf : Measurable f)
    (hi : Integrable f π) (h0 : ∀ x, 0≤f x) {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop,
      fixedWordMeasure π n {x | δ ≤ |wordMean f x - ∫ a, f a ∂π|} < ENNReal.ofReal η := by
  let c := δ/3
  let q := η/2
  have hc : 0<c := by dsimp [c]; positivity
  have hq : 0<q := by dsimp [q]; positivity
  obtain ⟨R,hR⟩ := ((truncatedTailMean_tendsto_zero π hf hi h0).eventually
    (gt_mem_nhds (lt_min hc (mul_pos hc hq)))).exists
  let u (x : X) := min (f x) (R:ℝ)
  let v (x : X) := f x-u x
  have hu : Measurable u := hf.min measurable_const
  have hv : Measurable v := hf.sub hu
  have u0 (x : X) : 0 ≤ u x := le_min (h0 x) (Nat.cast_nonneg R)
  have v0 (x : X) : 0 ≤ v x := sub_nonneg.mpr (min_le_left _ _)
  have uB (x : X) : |u x| ≤ (R:ℝ) := by rw [abs_of_nonneg (u0 x)]; exact min_le_right _ _
  have uI : Integrable u π := Integrable.of_bound hu.aestronglyMeasurable (R:ℝ)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using uB x)
  have vI : Integrable v π := hi.sub uI
  have vMean0 : 0 ≤ ∫ x, v x ∂π := integral_nonneg v0
  have vMeanLt : (∫ x, v x ∂π) < c := hR.trans_le (min_le_left _ _)
  have vMeanLt' : (∫ x, v x ∂π) < c*q := hR.trans_le (min_le_right _ _)
  have feq : f = fun x => u x+v x := funext fun x => by dsimp [v]; ring
  filter_upwards [wordMean_bad_event_of_bounded π hu (R:ℝ) (Nat.cast_nonneg _) uB hc hq,
    eventually_gt_atTop (0:ℕ)] with n hU hn
  let U : Set (Fin n→X) := {x | c ≤ |wordMean u x-∫ a, u a ∂π|}
  let V : Set (Fin n→X) := {x | c ≤ wordMean v x}
  let S : Set (Fin n→X) := {x | δ ≤ |wordMean f x-∫ a, f a ∂π|}
  let ν := fixedWordMeasure π n
  have hV : ν V < ENNReal.ofReal q := by
    have hm := markovRealIntegral ν (wordMean_measurable hv) (wordMean_integrable π vI)
      (wordMean_nonneg v0) V c (fun _ hx=>hx)
    rw [wordMean_integral π hn hv vI] at hm
    by_contra! hb
    have hle := (mul_le_mul' (le_refl (ENNReal.ofReal c)) hb).trans hm
    rw [← ENNReal.ofReal_mul hc.le] at hle
    exact (not_lt_of_ge hle) ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hc hq)).mpr vMeanLt')
  have hSV : S ⊆ U∪V := by
    intro x hx
    by_contra h
    have h₁ : |wordMean u x-∫ a, u a ∂π| < c := by
      exact lt_of_not_ge (fun q' => h (Or.inl q'))
    have h₂ : wordMean v x < c := lt_of_not_ge (fun q' => h (Or.inr q'))
    have hvnn := wordMean_nonneg v0 x
    have habs : |wordMean v x-∫ a, v a ∂π| ≤ wordMean v x+(∫ a, v a ∂π) := by
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hF : wordMean f x - ∫ a, f a ∂π =
        (wordMean u x - ∫ a, u a ∂π)+(wordMean v x - ∫ a, v a ∂π) := by
      rw [feq,wordMean_add,integral_add uI vI]
      ring
    have hh := abs_add_le (wordMean u x - ∫ a, u a ∂π) (wordMean v x - ∫ a, v a ∂π)
    rw [← hF] at hh
    change δ ≤ |wordMean f x - ∫ a, f a ∂π| at hx
    linarith [show c=δ/3 from rfl]
  change ν S < ENNReal.ofReal η
  calc
    _ ≤ ν (U∪V) := measure_mono hSV
    _ ≤ ν U+ν V := measure_union_le _ _
    _ < ENNReal.ofReal q+ENNReal.ofReal q := ENNReal.add_lt_add hU hV
    _ = _ := by rw [← ENNReal.ofReal_add hq.le hq.le]; congr 1; dsimp [q]; ring

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.wordMean_bad_event_of_integrable_nonneg
