module
public import SKColdCircleCellGeometry

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

def sampleCellAction (T : ℝ) (K : ℝ → ℝ)
    (S : PathP → ℝ → ℝ) (y : PathP) : ℝ :=
  (∫ q : ℝ×ℝ,S y q.1*K (q.1-q.2)*S y q.2 ∂((freeTime T).prod (freeTime T)))/2

theorem sampleCellPair_joint_meas {S : PathP → ℝ → ℝ}
    (hS : Measurable (Function.uncurry S)) {K : ℝ → ℝ} (hK : Measurable K) :
    Measurable (fun p : PathP×(ℝ×ℝ) => S p.1 p.2.1*K (p.2.1-p.2.2)*S p.1 p.2.2) := by
  have h1 : Measurable (fun p : PathP×(ℝ×ℝ) => p.2.1) := measurable_fst.comp measurable_snd
  have h2 : Measurable (fun p : PathP×(ℝ×ℝ) => p.2.2) := measurable_snd.comp measurable_snd
  exact (((hS.comp (measurable_fst.prodMk h1)).mul (hK.comp (h1.sub h2))).mul
    (hS.comp (measurable_fst.prodMk h2)))

private theorem sampleCellPair_abs {S : PathP → ℝ → ℝ} (hSb : ∀ y t, |S y t|≤1)
    {K : ℝ → ℝ} {B : ℝ} (hKb : ∀ t, |K t|≤B) (y : PathP) (u v : ℝ) :
    |S y u*K (u-v)*S y v|≤B := by
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (1:ℝ)*B*1 := mul_le_mul
      (mul_le_mul (hSb y u) (hKb _) (abs_nonneg _) zero_le_one)
      (hSb y v) (abs_nonneg _) (by linarith [hKb (u-v),abs_nonneg (K (u-v))])
    _ = _ := by ring

private theorem freeTime_prod_mem (T : ℝ) :
    ∀ᵐ q : ℝ×ℝ ∂((freeTime T).prod (freeTime T)),q.1∈Icc (-T) T ∧ q.2∈Icc (-T) T := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=-T) (b:=T))] with u hu
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=-T) (b:=T))] with v hv
  exact ⟨hu,hv⟩

/-- True restricted action convergence for physical sampled spins. Endpoint
aliasing is allowed outside the retained proper window: only eventual
agreement at times in the window is used. -/
theorem sampleCellAction_limit {S : ℕ → PathP → ℝ → ℝ}
    (hS : ∀ m,Measurable (Function.uncurry (S m))) (hSb : ∀ m y t, |S m y t|≤1)
    (T : ℝ)
    (hTail : ∀ y t, t∈Icc (-T) T → ∀ᶠ m in atTop,S m y t=signP y t)
    {K : ℝ → ℝ} {B : ℝ} (hK : Measurable K) (hKb : ∀ t, |K t|≤B) (y : PathP) :
    Tendsto (fun m => sampleCellAction T K (S m) y) atTop (𝓝 (freeAction T K y)) := by
  unfold sampleCellAction freeAction
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (bound := fun _ => B)
    (fun m => ((sampleCellPair_joint_meas (hS m) hK).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const _) (fun m => Eventually.of_forall fun q => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact sampleCellPair_abs (hSb m) hKb y q.1 q.2
  · filter_upwards [freeTime_prod_mem T] with q hq
    apply tendsto_const_nhds.congr'
    filter_upwards [hTail y q.1 hq.1,hTail y q.2 hq.2] with m h₁ h₂
    simp only [h₁,h₂,freePair,internalP]

theorem sampleCellGibbsPair_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    {S : ℕ → PathP → ℝ → ℝ} (hS : ∀ m,Measurable (Function.uncurry (S m)))
    (hSb : ∀ m y t, |S m y t|≤1) (T s t : ℝ)
    (hs : s∈Icc (-T) T) (ht : t∈Icc (-T) T)
    (hTail : ∀ y t, t∈Icc (-T) T → ∀ᶠ m in atTop,S m y t=signP y t)
    {K : ℝ → ℝ} {B : ℝ} (hK : Measurable K) (hKb : ∀ t, |K t|≤B) :
    Tendsto (fun m => ratioP μ (fun y => Real.exp (sampleCellAction T K (S m) y))
      (fun y => S m y s*S m y t)) atTop
      (𝓝 (freeResponse μ T K (fun y => signP y s*signP y t))) := by
  have hW (m : ℕ) : Measurable (fun y => Real.exp (sampleCellAction T K (S m) y)) := by
    apply Real.measurable_exp.comp
    exact (((sampleCellPair_joint_meas (hS m) hK).stronglyMeasurable.integral_prod_right
      (ν := (freeTime T).prod (freeTime T))).measurable).div_const _
  have hl (y : PathP) : Tendsto (fun m => Real.exp (sampleCellAction T K (S m) y)) atTop
      (𝓝 (freeWeight T K y)) :=
    (Real.continuous_exp.tendsto _).comp (sampleCellAction_limit hS hSb T hTail hK hKb y)
  have hB (m : ℕ) (y : PathP) : Real.exp (sampleCellAction T K (S m) y)≤Real.exp (freeCap T B) := by
    apply Real.exp_le_exp.mpr
    apply (le_abs_self _).trans
    rw [sampleCellAction,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),freeCap]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [←Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact sampleCellPair_abs (hSb m) hKb y q.1 q.2)
  have hSm (m : ℕ) (s : ℝ) : Measurable (fun y => S m y s) :=
    (hS m).comp (measurable_id.prodMk measurable_const)
  unfold freeResponse ratioP
  refine Tendsto.div ?_ ?_ (freeWeight_pos hK hKb T).ne'
  · refine tendsto_integral_of_dominated_convergence
      (bound := fun _ => Real.exp (freeCap T B))
      (fun m => ((hW m).mul ((hSm m s).mul (hSm m t))).aestronglyMeasurable)
      (integrable_const _) (fun m => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul (hB m y)
        (mul_le_mul (hSb m y s) (hSb m y t) (abs_nonneg _) zero_le_one)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le).trans_eq (by ring)
    · apply ((hl y).mul_const (signP y s*signP y t)).congr'
      filter_upwards [hTail y s hs,hTail y t ht] with m hs' ht'
      rw [hs',ht']
  · refine tendsto_integral_of_dominated_convergence
      (bound := fun _ => Real.exp (freeCap T B)) (fun m => (hW m).aestronglyMeasurable)
      (integrable_const _) (fun m => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall hl)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    exact hB m y

end SKCold
end
#print axioms SKCold.sampleCellAction_limit
#print axioms SKCold.sampleCellGibbsPair_limit
