module
public import SKColdFreeTelegraph

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- Physical finite-grid action of the exact two-dimensional free restriction;
the full line reference process supplies only its free Markov law. -/
def freeMeshAction (g : Grid) (m : ℕ) (T : ℝ) (K : ℝ → ℝ) (y : PathP) : ℝ :=
  quadP g m T (fun u => quadP g m T (internalP K y u))/2

def freeMeshWeight (g : Grid) (m : ℕ) (T : ℝ) (K : ℝ → ℝ) (y : PathP) : ℝ :=
  Real.exp (freeMeshAction g m T K y)

def meshLocalCap (T B : ℝ) : ℝ :=
  (∫ u, boxP T (∫ s, boxP T B s) u)/2

theorem freeMeshAction_limit (g : Grid) (T : ℝ) {K : ℝ → ℝ}
    (sk : Spectral K) (hi : Integrable K) (y : PathP) :
    Tendsto (fun m => freeMeshAction g m T K y) atTop (𝓝 (freeAction T K y)) := by
  have p := bath_profile sk hi
  have hcap : ∀ t : ℝ, |K t|≤K 0 := fun t =>
    (abs_of_nonneg (p.nn t)).trans_le (p.dec (by simp))
  rw [freeAction_eq_marked_internal (specContinuous sk).measurable hcap T y]
  unfold freeMeshAction
  apply Tendsto.div_const
  apply quadLimit g T (boxNN T (p.nn 0))
  · filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one)] with m hm
    exact fun u => quadCap g T (p.nn 0) hm.le (pairCapP p y u)
  intro t
  refine quadLimit g T (p.nn 0)
    (Eventually.of_forall fun m => pairCapP p y (sampleTime g m t)) ?_
  intro s
  exact ((rightSignP g y t).mul (((specContinuous sk).tendsto (t-s)).comp
    ((timeLimit g t).sub (timeLimit g s)))).mul (rightSignP g y s)

theorem measurable_freeQuad (g : Grid) (m : ℕ) (T : ℝ) {F : PathP → ℝ → ℝ}
    (hF : ∀ t, Measurable (fun y => F y t)) :
    Measurable (fun y => quadP g m T (F y)) := by
  unfold quadP
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro i _
  by_cases h : |site g m i|≤T
  · simpa only [meshFn,if_pos h] using hF (site g m i)
  · simp only [meshFn,if_neg h]
    exact measurable_const

theorem freeMeshAction_meas (g : Grid) (m : ℕ) (T : ℝ) (K : ℝ → ℝ) :
    Measurable (freeMeshAction g m T K) := by
  unfold freeMeshAction
  apply Measurable.div_const
  apply measurable_freeQuad
  intro u
  apply measurable_freeQuad
  intro s
  unfold internalP
  exact ((signCoordP u).mul_const _).mul (signCoordP s)

theorem freeMeshAction_bound (g : Grid) (T : ℝ) {K : ℝ → ℝ} (p : Profile K)
    {m : ℕ} (hm : g.step m≤1) (y : PathP) :
    |freeMeshAction g m T K y|≤meshLocalCap T (K 0) := by
  rw [freeMeshAction,meshLocalCap,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact div_le_div_of_nonneg_right (quadCap g T (boxNN _ (p.nn 0)) hm
    (fun u => quadCap g T (p.nn 0) hm (pairCapP p y u))) (by norm_num)

/-- Fixed-window free physical mesh Gibbs expectation converges to the exact
normalized continuum free response (no pins and no exterior interaction).
Both marked physical times are followed along the actual proof grid. -/
theorem physical_free_mesh_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (_prior : RateP Γ μ) (g : Grid) (T s t : ℝ) {K : ℝ → ℝ}
    (sk : Spectral K) (hi : Integrable K) :
    Tendsto (fun m => ratioP μ (freeMeshWeight g m T K)
      (fun y => signP y (sampleTime g m s) * signP y (sampleTime g m t))) atTop
      (𝓝 (freeResponse μ T K (fun y => signP y s*signP y t))) := by
  have p := bath_profile sk hi
  have hk0 : ∀ x, |K x|≤K 0 := fun x => (abs_of_nonneg (p.nn x)).trans_le (p.dec (by simp))
  have wm (m : ℕ) : Measurable (freeMeshWeight g m T K) :=
    Real.measurable_exp.comp (freeMeshAction_meas g m T K)
  have hl (y : PathP) : Tendsto (fun m => freeMeshWeight g m T K y) atTop
      (𝓝 (freeWeight T K y)) :=
    (Real.continuous_exp.tendsto _).comp (freeMeshAction_limit g T sk hi y)
  have bd : ∀ᶠ m in atTop, ∀ y, |freeMeshWeight g m T K y|≤Real.exp (meshLocalCap T (K 0)) := by
    filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one)] with m hm
    intro y
    unfold freeMeshWeight
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (freeMeshAction_bound g T p hm.le y))
  unfold freeResponse ratioP
  refine Tendsto.div ?_ ?_ (freeWeight_pos (specContinuous sk).measurable hk0 T).ne'
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T (K 0)))
      (Eventually.of_forall fun m => ((wm m).mul ((signCoordP _).mul (signCoordP _))).aestronglyMeasurable)
      ?_ (integrable_const _) (Eventually.of_forall fun y => (hl y).mul
        ((rightSignP g y s).mul (rightSignP g y t)))
    exact bd.mono fun m hm => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,signUnitP,mul_one,mul_one]
      exact hm y
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T (K 0)))
      (Eventually.of_forall fun m => (wm m).aestronglyMeasurable)
      (bd.mono fun m hm => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hm y)
      (integrable_const _) (Eventually.of_forall hl)

end SKCold
end

#print axioms SKCold.freeMeshAction_limit
#print axioms SKCold.physical_free_mesh_limit
