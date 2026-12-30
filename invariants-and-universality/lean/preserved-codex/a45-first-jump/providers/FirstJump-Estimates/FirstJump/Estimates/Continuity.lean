import FirstJump.Estimates.Finite

/-! Continuity in the input and the evaluation point by uniform L¹ approximation. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

variable {P : Set Pair} {T : Tape → Tape → Tape} {I : Set Tape} {c : ℝ≥0∞}
  {v : Family} {V : Finset Tape} {H : Field}

def half (d : ℕ) : ℝ := (1/2 : ℝ)^d

theorem half_pos (d : ℕ) : 0 < half d := by unfold half; positivity

theorem half_zero : Tendsto half atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem Marginal.cost (h : Marginal T I c) (q : Selector) :
    (2 : ℝ≥0∞)^q.k * c ≠ ∞ :=
  ENNReal.mul_ne_top (by finiteness) h.finite

theorem Marginal.selected (h : Marginal T I c) (q : Selector) (w : ↥I) :
    q.law.map (lift fun r => T r w.val) ≤ ((2 : ℝ≥0∞)^q.k * c) • ν :=
  q.marginal (h.meas _ w.property) (h.law _ w.property)

def vertex (q : Selector) (P : Set Pair) (T : Tape → Tape → Tape) (v : Family)
    (a : Tape) (g : Pair → ℝ) (p : Tape × ↥I) : ℝ :=
  ∫ o, (gate P (v p.1) a).indicator (g ∘ out (fun r => T r p.2.val)) o ∂q.law.prod μ

theorem vertex_bounded (q : Selector) (hp : MeasurableSet P) (ht : Marginal T I c)
    (hv : Stage v V) (a : Tape) (g : BoundedContinuousFunction Pair ℝ) :
    Continuous (vertex (I := I) q P T v a g) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  unfold vertex
  refine continuousAt_of_dominated (bound := fun _ => ‖g‖) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun b => ?_
    exact ((g.continuous.measurable.comp (out_measurable (ht.meas _ b.2.property))).indicator
      (hv.gate_meas hp _ a)).aestronglyMeasurable
  · exact Eventually.of_forall fun b => Eventually.of_forall fun o =>
      (norm_indicator_le_norm_self _ _).trans (g.norm_coe_le_norm _)
  · have hall := q.fst_ae (ht.cont _ p.2.property)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := μ)).ae hall] with o ho
    have m : ContinuousAt (fun b : Tape × ↥I => out (fun r => T r b.2.val) o) p :=
      ((ho.comp continuous_subtype_val.continuousAt).comp continuous_snd.continuousAt).prodMk
        continuousAt_const
    by_cases he : sample o ∈ P ∧ v p.1 (sample o) = a
    · apply (g.continuous.continuousAt.comp m).congr_of_eventuallyEq
      filter_upwards [hv.stable p (sample o)] with b hb
      exact indicator_of_mem (s := gate P (v b.1) a) ⟨he.1,hb.trans he.2⟩ _
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hv.stable p (sample o)] with b hb
      exact indicator_of_notMem (s := gate P (v b.1) a)
        (fun e => he ⟨e.1,hb.symm.trans e.2⟩) _

theorem vertex_continuous (q : Selector) (hp : MeasurableSet P) (ht : Marginal T I c)
    (hv : Stage v V) (a : Tape) {g : Pair → ℝ} (hg : Integrable g ν) :
    Continuous (vertex (I := I) q P T v a g) := by
  choose G hG using fun n => hg.exists_boundedContinuous_integral_sub_le (half_pos n)
  let K := (2 : ℝ≥0∞)^q.k * c
  have u : TendstoUniformly (fun n => vertex (I := I) q P T v a (G n))
      (vertex q P T v a g) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have t : Tendsto (fun n => K.toReal * half n) atTop (𝓝 0) := by
      simpa using half_zero.const_mul K.toReal
    filter_upwards [t.eventually (gt_mem_nhds hε)] with n hn
    intro p
    have hm := ht.meas _ p.2.property
    have hd := ht.selected q p.2
    have m := hv.gate_meas hp p.1 a
    let F := out (fun r => T r p.2.val)
    have hG₀ := (hG n).2
    have hsub := hg.sub hG₀
    have dF : (q.law.prod μ).map F ≤ K • ν := by unfold F; rw [out_law hm]; exact hd
    rw [Real.dist_eq, ← Real.norm_eq_abs, vertex, vertex, ← integral_sub
      ((pulled_integrable (ht.cost q) hm hd hg).indicator m)
      ((pulled_integrable (ht.cost q) hm hd hG₀).indicator m)]
    refine lt_of_le_of_lt ?_ hn
    refine le_trans (norm_integral_le_of_norm_le
      (pulled_integrable (ht.cost q) hm hd hsub.norm) ?_) ?_
    · apply Eventually.of_forall
      intro o
      by_cases he : o ∈ gate P (v p.1) a
      · rw [indicator_of_mem he, indicator_of_mem he]; exact le_rfl
      · rw [indicator_of_notMem he, indicator_of_notMem he, sub_zero, norm_zero]
        exact norm_nonneg _
    · exact (density_integral (ht.cost q) (out_measurable hm) dF hsub.norm
        (fun _ => norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hG n).1 ENNReal.toReal_nonneg)
  exact u.continuous (Frequently.of_forall fun n => vertex_bounded q hp ht hv a (G n))

theorem Stage.raw_continuous (hv : Stage v V) (q : Selector) (hp : MeasurableSet P)
    (ht : Marginal T I c) (hH : ∀ a, Integrable (H a) ν) :
    Continuous (fun p : Tape × ↥I => raw q P (fun r => T r p.2.val) (v p.1) H) := by
  have eq : (fun p : Tape × ↥I => raw q P (fun r => T r p.2.val) (v p.1) H) =
      fun p => ∑ a ∈ V, vertex q P T v a (H a) p := by
    funext p
    unfold raw vertex
    simp_rw [hv.split]
    apply integral_finsetSum
    intro a _
    exact (pulled_integrable (ht.cost q) (ht.meas _ p.2.property)
      (ht.selected q p.2) (hH a)).indicator (hv.gate_meas hp _ a)
  rw [eq]
  exact continuous_finsetSum _ fun a _ => vertex_continuous q hp ht hv a (hH a)

end FirstJump.Estimates
