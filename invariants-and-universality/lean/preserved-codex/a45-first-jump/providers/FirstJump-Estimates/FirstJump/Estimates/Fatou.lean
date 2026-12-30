import FirstJump.Estimates.Finite

/-! Fatou at the limiting vertex via dominated convergence of minima.
There is no evaluation of an a.e. inequality at the limiting parameter. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

variable {q : Selector} {P : Set Pair} {f : Tape → Tape} {c : ℝ≥0∞}
    {v : ℕ → Family} {V : ℕ → Finset Tape} {H B : Field}

theorem fatou_lower {α : Type} [MeasurableSpace α] {ρ : Measure α}
    {F : ℕ → α → ℝ} {b : α → ℝ} {L : ℝ}
    (hi : ∀ d, Integrable (F d) ρ) (hb : Integrable b ρ) (hb0 : 0 ≤ b)
    (hn : ∀ d, 0 ≤ᵐ[ρ] F d)
    (hl : ∀ᵐ a ∂ρ, ∀ t < b a, ∀ᶠ d in atTop, t < F d a)
    (hL : Tendsto (fun d => ∫ a, F d a ∂ρ) atTop (𝓝 L)) :
    (∫ a, b a ∂ρ) ≤ L := by
  have h : Tendsto (fun d => ∫ a, (b ⊓ F d) a ∂ρ) atTop (𝓝 (∫ a, b a ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence b (fun d =>
      (hb.inf (hi d)).aestronglyMeasurable) hb ?_ ?_
    · intro d
      filter_upwards [hn d] with a ha
      rw [Real.norm_of_nonneg (show 0 ≤ (b ⊓ F d) a from le_inf (hb0 a) ha)]
      exact inf_le_left
    · filter_upwards [hl] with a ha
      refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
      · filter_upwards [ha t ht] with d hd
        exact lt_min ht hd
      · exact Eventually.of_forall fun _ => lt_of_le_of_lt inf_le_left ht
  exact le_of_tendsto_of_tendsto' h hL fun d =>
    integral_mono (hb.inf (hi d)) (hi d) inf_le_right

theorem lower (hp : MeasurableSet P) (hc : c ≠ ∞) (hf : Measurable f)
    (hl : q.law.map (lift f) ≤ c • ν) (hv : ∀ d, Stage (v d) (V d))
    (hH : ∀ a, Integrable (H a) ν)
    (hB : LowerSemicontinuous (Function.uncurry B))
    (h01 : ∀ a y, B a y ∈ Icc (0 : ℝ) 1)
    (hmaj : ∀ a, B a ≤ᵐ[ν] H a)
    (x : Tape) {u : Pair → Tape} (hu : Measurable u)
    (hlim : ∀ R, Tendsto (fun d => v d x R) atTop (𝓝 (u R)))
    {L : ℝ} (hL : Tendsto (fun d => raw q P f (v d x) H) atTop (𝓝 L)) :
    raw q P f u B ≤ L := by
  have ib : Integrable (term P f u B) (q.law.prod μ) := by
    apply Integrable.indicator _ (hp.preimage sample_measurable)
    refine (integrable_const (1 : ℝ)).mono'
      (hB.measurable.comp ((hu.comp sample_measurable).prodMk
        (out_measurable hf))).aestronglyMeasurable ?_
    refine Eventually.of_forall fun o => ?_
    have h := h01 (u (sample o)) (out f o)
    exact (Real.norm_of_nonneg h.1).le.trans h.2
  have b0 (u' : Pair → Tape) : 0 ≤ term P f u' B := by
    intro o
    by_cases h : sample o ∈ P
    · simpa [term, h] using (h01 (u' (sample o)) (out f o)).1
    · simp [term,h]
  have stages : ∀ᵐ o ∂q.law.prod μ, ∀ d,
      term P f (v d x) B o ≤ term P f (v d x) H o := by
    apply ae_all_iff.mpr
    intro d
    filter_upwards [(hv d).ae hf hl (D := fun a y => B a y ≤ H a y) hmaj x] with o ho
    by_cases h : sample o ∈ P
    · simpa [term,h] using ho
    · simp [term,h]
  refine fatou_lower (fun d => (hv d).integrable hp hc hf hl hH x) ib (b0 u) ?_ ?_ hL
  · intro d
    filter_upwards [stages] with o ho
    exact (b0 _ o).trans (ho d)
  · filter_upwards [stages] with o ho
    intro t ht
    by_cases h : sample o ∈ P
    · simp only [term, mem_preimage, h, indicator_of_mem] at ht
      have a : Tendsto (fun d => (v d x (sample o),out f o)) atTop
          (𝓝 (u (sample o),out f o)) :=
        (hlim _).prodMk_nhds tendsto_const_nhds
      filter_upwards [a.eventually (hB _ t ht)] with d hd
      apply lt_of_lt_of_le _ (ho d)
      simpa [term,h] using hd
    · exact Eventually.of_forall fun d => by simpa [term,h] using ht

end FirstJump.Estimates
