module
public import SKColdFreeMeshLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

private theorem boundedPairCap {K : ℝ → ℝ} {B : ℝ} (hK : ∀ x,|K x|≤B)
    (y : PathP) (t s : ℝ) : |internalP K y t s|≤B := by
  unfold internalP
  rw [abs_mul,abs_mul,signUnitP,signUnitP,one_mul,mul_one]
  exact hK _

/-- The actual bounded finite-window quadrature needs no global spectral
representation or line integrability. The input K may therefore be the
continuous periodic kernel and μ the actual closed telegraph prior. -/
theorem boundedMeshAction_limit (g : Grid) (T : ℝ) {K : ℝ → ℝ} {B : ℝ}
    (hC : Continuous K) (hB : 0≤B) (hK : ∀ t,|K t|≤B) (y : PathP) :
    Tendsto (fun m => freeMeshAction g m T K y) atTop (𝓝 (freeAction T K y)) := by
  rw [freeAction_eq_marked_internal hC.measurable hK T y]
  unfold freeMeshAction
  apply Tendsto.div_const
  apply quadLimit g T (boxNN T hB)
  · filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one)] with m hm
    intro u
    exact quadCap g T hB hm.le (boundedPairCap hK y u)
  intro t
  apply quadLimit g T hB (Eventually.of_forall fun m => boundedPairCap hK y (sampleTime g m t))
  intro s
  exact ((rightSignP g y t).mul ((hC.tendsto (t-s)).comp
    ((timeLimit g t).sub (timeLimit g s)))).mul (rightSignP g y s)

theorem boundedMeshAction_cap (g : Grid) (T : ℝ) {K : ℝ → ℝ} {B : ℝ}
    (hB : 0≤B) (hK : ∀ t,|K t|≤B)
    {m : ℕ} (hm : g.step m≤1) (y : PathP) :
    |freeMeshAction g m T K y|≤meshLocalCap T B := by
  rw [freeMeshAction,meshLocalCap,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact div_le_div_of_nonneg_right (quadCap g T (boxNN _ hB) hm
    (fun u => quadCap g T hB hm (boundedPairCap hK y u))) (by norm_num)

theorem physical_bounded_box_mesh_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    (g : Grid) (T s t : ℝ) {K : ℝ → ℝ} {B : ℝ}
    (hC : Continuous K) (hB : 0≤B) (hK : ∀ x,|K x|≤B) :
    Tendsto (fun m => ratioP μ (freeMeshWeight g m T K)
      (fun y => signP y (sampleTime g m s)*signP y (sampleTime g m t))) atTop
      (𝓝 (freeResponse μ T K (fun y => signP y s*signP y t))) := by
  have wm (m : ℕ) : Measurable (freeMeshWeight g m T K) :=
    Real.measurable_exp.comp (freeMeshAction_meas g m T K)
  have hl (y : PathP) : Tendsto (fun m => freeMeshWeight g m T K y) atTop
      (𝓝 (freeWeight T K y)) :=
    (Real.continuous_exp.tendsto _).comp (boundedMeshAction_limit g T hC hB hK y)
  have bd : ∀ᶠ m in atTop, ∀ y, |freeMeshWeight g m T K y|≤Real.exp (meshLocalCap T B) := by
    filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one)] with m hm
    intro y
    unfold freeMeshWeight
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (boundedMeshAction_cap g T hB hK hm.le y))
  unfold freeResponse ratioP
  refine Tendsto.div ?_ ?_ (freeWeight_pos hC.measurable hK T).ne'
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T B))
      (Eventually.of_forall fun m => ((wm m).mul ((signCoordP _).mul (signCoordP _))).aestronglyMeasurable)
      ?_ (integrable_const _) (Eventually.of_forall fun y => (hl y).mul
        ((rightSignP g y s).mul (rightSignP g y t)))
    exact bd.mono fun m hm => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,signUnitP,mul_one,mul_one]
      exact hm y
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T B))
      (Eventually.of_forall fun m => (wm m).aestronglyMeasurable)
      (bd.mono fun m hm => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hm y)
      (integrable_const _) (Eventually.of_forall hl)

end SKCold
end

#print axioms SKCold.boundedMeshAction_limit
#print axioms SKCold.physical_bounded_box_mesh_limit
