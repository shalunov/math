module
public import DLRBridge

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SKCold

/-- The actual free-window time measure; no pins and no outer-field term.
The two copies have the original ordinary time normalization. -/
def freeTime (T : ℝ) : Measure ℝ := volume.restrict (Icc (-T) T)

instance freeTimeFinite (T : ℝ) : IsFiniteMeasure (freeTime T) :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- Same internal interaction as in Marked.lineActP, before exterior pinning. -/
def freePair (K : ℝ → ℝ) (y : Marked.PathP) (q : ℝ × ℝ) : ℝ :=
  Marked.internalP K y q.1 q.2

def freeAction (T : ℝ) (K : ℝ → ℝ) (y : Marked.PathP) : ℝ :=
  (∫ q, freePair K y q ∂((freeTime T).prod (freeTime T))) / 2

def freeWeight (T : ℝ) (K : ℝ → ℝ) (y : Marked.PathP) : ℝ :=
  Real.exp (freeAction T K y)

/-- Gibbs expectation under the original free telegraph prior on a fixed window.
The observable can be any bounded measurable path test (in particular two spins). -/
def freeResponse (μ : Measure Marked.PathP) (T : ℝ) (K : ℝ → ℝ)
    (f : Marked.PathP → ℝ) : ℝ :=
  Marked.ratioP μ (freeWeight T K) f

theorem freePair_meas {K : ℝ → ℝ} (hk : Measurable K) :
    Measurable (fun q : Marked.PathP × (ℝ × ℝ) => freePair K q.1 q.2) := by
  have h1 : Measurable (fun q : Marked.PathP × (ℝ × ℝ) => q.2.1) :=
    measurable_fst.comp measurable_snd
  have h2 : Measurable (fun q : Marked.PathP × (ℝ × ℝ) => q.2.2) :=
    measurable_snd.comp measurable_snd
  have hs := Marked.signJointP Marked.proofGridP
  unfold freePair Marked.internalP
  exact ((hs.comp (measurable_fst.prodMk h1)).mul (hk.comp (h1.sub h2))).mul
    (hs.comp (measurable_fst.prodMk h2))

theorem freeAction_meas {K : ℝ → ℝ} (hk : Measurable K) (T : ℝ) :
    Measurable (freeAction T K) :=
  (((freePair_meas hk).stronglyMeasurable.integral_prod_right
      (ν := (freeTime T).prod (freeTime T))).measurable).div_const 2

theorem freePair_abs (K : ℝ → ℝ) (y : Marked.PathP) (q : ℝ × ℝ) :
    |freePair K y q| = |K (q.1-q.2)| := by
  rw [freePair, Marked.internalP, abs_mul, abs_mul, Marked.signUnitP,
    Marked.signUnitP, one_mul, mul_one]

theorem freeMesh_indicator (T : ℝ) (f : ℝ → ℝ) :
    Marked.meshFn T f = (Icc (-T) T).indicator f := by
  funext t
  have e : t ∈ Icc (-T) T ↔ |t| ≤ T := abs_le.symm
  simp only [Marked.meshFn,Set.indicator,e]

/-- The action uses literally the checked R102 DLR's interior term, with the
    zero-bias exterior term deleted. -/
theorem freeAction_eq_marked_internal {K : ℝ → ℝ} (hM : Measurable K)
    {B : ℝ} (hB : ∀ x, |K x| ≤ B) (T : ℝ) (y : Marked.PathP) :
    freeAction T K y =
      (∫ u, Marked.meshFn T
        (fun u => ∫ s, Marked.meshFn T (Marked.internalP K y u) s) u)/2 := by
  have hi : Integrable (freePair K y) ((freeTime T).prod (freeTime T)) :=
    (integrable_const B).mono'
      ((freePair_meas hM).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs,freePair_abs]; exact hB _)
  unfold freeAction
  rw [integral_prod _ hi]
  simp only [freeMesh_indicator,integral_indicator measurableSet_Icc,freeTime,freePair]

def freeCap (T B : ℝ) : ℝ :=
  B * ((freeTime T).prod (freeTime T)).real univ / 2

theorem freeAction_bound {K : ℝ → ℝ} {B : ℝ}
    (hB : ∀ t, |K t| ≤ B) (T : ℝ) (y : Marked.PathP) :
    |freeAction T K y| ≤ freeCap T B := by
  rw [freeAction, abs_div, abs_of_nonneg (by norm_num : (0:ℝ)≤2), freeCap]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs,freePair_abs]; exact hB _)

theorem freeAction_limit {Kn : ℕ → ℝ → ℝ} {K : ℝ → ℝ} {B : ℝ}
    (hM : ∀ n, Measurable (Kn n)) (hB : ∀ n t, |Kn n t| ≤ B)
    (hK : ∀ t, Tendsto (fun n => Kn n t) atTop (𝓝 (K t)))
    (T : ℝ) (y : Marked.PathP) :
    Tendsto (fun n => freeAction T (Kn n) y) atTop (𝓝 (freeAction T K y)) := by
  unfold freeAction
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (bound := fun _ => B)
    (fun n => ((freePair_meas (hM n)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const B) (fun n => Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ?_)
  · rw [Real.norm_eq_abs,freePair_abs]; exact hB n _
  · unfold freePair Marked.internalP
    exact ((hK (q.1-q.2)).const_mul (Marked.signP y q.1)).mul_const (Marked.signP y q.2)

theorem freeWeight_int {μ : Measure Marked.PathP} [IsProbabilityMeasure μ]
    {K : ℝ → ℝ} (hM : Measurable K) {B : ℝ} (hB : ∀ t, |K t| ≤ B) (T : ℝ) :
    Integrable (freeWeight T K) μ := by
  refine (integrable_const (Real.exp (freeCap T B))).mono'
    ((Real.measurable_exp.comp (freeAction_meas hM T)).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, freeWeight, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (freeAction_bound hB T y))

theorem freeWeight_pos {μ : Measure Marked.PathP} [IsProbabilityMeasure μ]
    {K : ℝ → ℝ} (hM : Measurable K) {B : ℝ} (hB : ∀ t, |K t| ≤ B) (T : ℝ) :
    0 < ∫ y, freeWeight T K y ∂μ := by
  have H : (∫ _y : Marked.PathP, Real.exp (-(freeCap T B)) ∂μ) ≤
      ∫ y, freeWeight T K y ∂μ :=
    integral_mono_ae (integrable_const _) (freeWeight_int hM hB T)
      (Eventually.of_forall fun y => Real.exp_le_exp.mpr
        ((neg_le_of_abs_le (freeAction_bound hB T y))))
  simpa using (Real.exp_pos (-(freeCap T B))).trans_le (by simpa using H)

/-- Actual normalized tilt continuity for the original observable path prior.
The same probability measure is retained at every bath, without any endpoint pins. -/
theorem freeResponse_limit {μ : Measure Marked.PathP} [IsProbabilityMeasure μ]
    {Kn : ℕ → ℝ → ℝ} {K : ℝ → ℝ} {B M : ℝ}
    (hM : ∀ n, Measurable (Kn n)) (hKm : Measurable K)
    (hB : ∀ n t, |Kn n t| ≤ B) (hKb : ∀ t, |K t| ≤ B)
    (hK : ∀ t, Tendsto (fun n => Kn n t) atTop (𝓝 (K t)))
    (T : ℝ) {f : Marked.PathP → ℝ} (hf : Measurable f) (hfB : ∀ y, |f y| ≤ M) :
    Tendsto (fun n => freeResponse μ T (Kn n) f) atTop (𝓝 (freeResponse μ T K f)) := by
  have weighted (A : ℝ → ℝ) (hA : Measurable A) : Measurable (freeWeight T A) :=
    Real.measurable_exp.comp (freeAction_meas hA T)
  have lim (y : Marked.PathP) :
      Tendsto (fun n => freeWeight T (Kn n) y) atTop (𝓝 (freeWeight T K y)) :=
    (Real.continuous_exp.tendsto _).comp (freeAction_limit hM hB hK T y)
  unfold freeResponse Marked.ratioP
  refine Tendsto.div ?_ ?_ (freeWeight_pos hKm hKb T).ne'
  · refine tendsto_integral_of_dominated_convergence
      (bound := fun _ => Real.exp (freeCap T B) * M)
      (fun n => ((weighted _ (hM n)).mul hf).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => (lim y).mul_const (f y))
    rw [Real.norm_eq_abs, abs_mul, freeWeight, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (freeAction_bound (hB n) T y)))
      (hfB _) (abs_nonneg _) (Real.exp_pos _).le
  · refine tendsto_integral_of_dominated_convergence (bound := fun _ => Real.exp (freeCap T B))
      (fun n => (weighted _ (hM n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall lim)
    rw [Real.norm_eq_abs, freeWeight, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (freeAction_bound (hB n) T y))

/-- The literal R102 Ch6 clipped local bath step, at fixed free-window size.
The liminf hypothesis does not assume convergence of the uncut circle baths. -/
theorem freeTelemetry_clipped {μ : Measure Marked.PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (_prior : Marked.RateP Γ μ) (T s t : ℝ)
    {J : ℕ → ℝ → ℝ} {K : ℝ → ℝ} {B : ℝ}
    (hJ : ∀ n, Measurable (J n)) (hK : Measurable K)
    (hJn : ∀ n x, 0 ≤ J n x) (hKn : ∀ x, 0 ≤ K x)
    (hB : ∀ x, K x ≤ B)
    (hlower : ∀ x ε, 0 < ε → ∀ᶠ n in atTop, K x-ε < J n x) :
    Tendsto (fun n => freeResponse μ T (fun x => min (J n x) (K x))
      (fun y => Marked.signP y s * Marked.signP y t)) atTop
      (𝓝 (freeResponse μ T K (fun y => Marked.signP y s * Marked.signP y t))) := by
  refine freeResponse_limit (M := 1) (fun n => (hJ n).min hK) hK
    (fun n x => ?_) (fun x => by rw [abs_of_nonneg (hKn x)]; exact hB x)
    (fun x => ?_) T ((Marked.signCoordP s).mul (Marked.signCoordP t)) ?_
  · rw [abs_of_nonneg (le_min (hJn n x) (hKn x))]
    exact (min_le_right _ _).trans (hB x)
  · refine Metric.tendsto_nhds.mpr fun ε hp => ?_
    filter_upwards [hlower x ε hp] with n hn
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _))]
    have l : K x - ε < min (J n x) (K x) := lt_min hn (by linarith)
    linarith
  · intro y
    rw [abs_mul, Marked.signUnitP, Marked.signUnitP, one_mul]

end SKCold
end

#print axioms SKCold.freeAction_limit
#print axioms SKCold.freeResponse_limit
#print axioms SKCold.freeTelemetry_clipped
#print axioms SKCold.freeAction_eq_marked_internal
