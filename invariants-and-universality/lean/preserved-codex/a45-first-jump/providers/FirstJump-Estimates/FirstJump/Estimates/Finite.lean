import FirstJump.Estimates.Selector

/-! Finite-depth averages. The independent sampling order is (r,u) then t.
Only the first two coordinates are involved in the selector. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

abbrev Family := Tape → Pair → Tape
abbrev Field := Tape → Pair → ℝ

structure Stage (v : Family) (V : Finset Tape) : Prop where
  cont : Continuous (Function.uncurry v)
  mem : ∀ x R, v x R ∈ V

/-- One fixed strip of input scalars. -/
structure Marginal (T : Tape → Tape → Tape) (I : Set Tape) (c : ℝ≥0∞) : Prop where
  finite : c ≠ ∞
  meas : ∀ w ∈ I, Measurable fun r => T r w
  cont : ∀ w ∈ I, ∀ᵐ r ∂μ, ContinuousAt (T r) w
  law : ∀ w ∈ I, μ.map (fun r => T r w) ≤ c • μ

def sample (o : Ω) : Pair := (o.1.1, o.2)

def out (f : Tape → Tape) (o : Ω) : Pair := lift f o.1

theorem sample_measurable : Measurable sample :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

theorem out_measurable {f : Tape → Tape} (h : Measurable f) : Measurable (out f) :=
  (lift_measurable h).comp measurable_fst

theorem out_law {q : Selector} {f : Tape → Tape} (h : Measurable f) :
    (q.law.prod μ).map (out f) = q.law.map (lift f) := by
  change Measure.map (lift f ∘ Prod.fst) _ = _
  rw [← Measure.map_map (lift_measurable h) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

def term (P : Set Pair) (f : Tape → Tape) (v : Pair → Tape) (H : Field) : Ω → ℝ :=
  (sample ⁻¹' P).indicator fun o => H (v (sample o)) (out f o)

def raw (q : Selector) (P : Set Pair) (f : Tape → Tape) (v : Pair → Tape) (H : Field) : ℝ :=
  ∫ o, term P f v H o ∂q.law.prod μ

def mean (q : Selector) (P : Set Pair) (f : Tape → Tape) (v : Pair → Tape) (H : Field) : ℝ :=
  (ν.real P)⁻¹ * raw q P f v H

def gate (P : Set Pair) (v : Pair → Tape) (a : Tape) : Set Ω :=
  {o | sample o ∈ P ∧ v (sample o) = a}

variable {q : Selector} {P : Set Pair} {f : Tape → Tape} {c : ℝ≥0∞}
  {T : Tape → Tape → Tape} {I : Set Tape} {v : Family} {V : Finset Tape} {H G : Field}

theorem Stage.gate_meas (hv : Stage v V) (hp : MeasurableSet P) (x a : Tape) :
    MeasurableSet (gate P (v x) a) := by
  exact (hp.preimage sample_measurable).inter (measurableSet_eq_fun
    (hv.cont.measurable.comp (measurable_const.prodMk sample_measurable)) measurable_const)

theorem Stage.stable (hv : Stage v V) (p : Tape × ↥I) (R : Pair) :
    ∀ᶠ b : Tape × ↥I in 𝓝 p, v b.1 R = v p.1 R := by
  have m : Continuous (fun b : Tape × ↥I => v b.1 R) :=
    hv.cont.comp (continuous_fst.prodMk continuous_const)
  have cl := (V.erase (v p.1 R)).finite_toSet.isClosed
  filter_upwards [m.continuousAt (x := p) (cl.isOpen_compl.mem_nhds (by simp))] with b hb
  exact by simpa [hv.mem] using hb

theorem Stage.split (hv : Stage v V) (x : Tape) (o : Ω) :
    term P f (v x) H o = ∑ a ∈ V, (gate P (v x) a).indicator (H a ∘ out f) o := by
  by_cases h : sample o ∈ P
  · rw [Finset.sum_eq_single_of_mem (v x (sample o)) (hv.mem _ _)]
    · simp [gate, term, h]
    · intro a _ ha
      simp [gate, h, Ne.symm ha]
  · simp [gate, term, h]

theorem pulled_integrable (hc : c ≠ ∞) (hf : Measurable f)
    (hl : q.law.map (lift f) ≤ c • ν) {g : Pair → ℝ} (hg : Integrable g ν) :
    Integrable (g ∘ out f) (q.law.prod μ) := by
  apply Integrable.comp_measurable _ (out_measurable hf)
  rw [out_law hf]
  exact (hg.smul_measure hc).mono_measure hl

theorem Stage.integrable (hv : Stage v V) (hp : MeasurableSet P)
    (hc : c ≠ ∞) (hf : Measurable f) (hl : q.law.map (lift f) ≤ c • ν)
    (hH : ∀ a, Integrable (H a) ν) (x : Tape) :
    Integrable (term P f (v x) H) (q.law.prod μ) := by
  rw [show term P f (v x) H = _ from funext (hv.split x)]
  exact integrable_finsetSum _ fun a _ =>
    (pulled_integrable hc hf hl (hH a)).indicator (hv.gate_meas hp x a)

/-- Simultaneous null-set transfer at all vertices of a finite level. -/
theorem Stage.ae (hv : Stage v V) (hf : Measurable f)
    (hl : q.law.map (lift f) ≤ c • ν)
    {D : Tape → Pair → Prop} (hd : ∀ a, ∀ᵐ y ∂ν, D a y) (x : Tape) :
    ∀ᵐ o ∂q.law.prod μ, D (v x (sample o)) (out f o) := by
  have h : QuasiMeasurePreserving (out f) (q.law.prod μ) ν :=
    ⟨out_measurable hf, Measure.absolutelyContinuous_of_le_smul ((out_law hf).le.trans hl)⟩
  have hall : ∀ᵐ o ∂q.law.prod μ, ∀ a ∈ (V : Set Tape), D a (out f o) :=
    (ae_ball_iff V.countable_toSet).mpr fun a _ => h.ae (hd a)
  filter_upwards [hall] with o ho
  exact ho _ (hv.mem _ _)

theorem Stage.representatives (hv : Stage v V) (hf : Measurable f)
    (hl : q.law.map (lift f) ≤ c • ν)
    (h : ∀ a, H a =ᵐ[ν] G a) (x : Tape) :
    mean q P f (v x) H = mean q P f (v x) G := by
  unfold mean raw
  congr 1
  apply integral_congr_ae
  filter_upwards [hv.ae hf hl (D := fun a y => H a y = G a y) h x] with o ho
  by_cases hy : sample o ∈ P <;> simp [term, hy, ho]

end FirstJump.Estimates
