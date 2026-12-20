module
public import SKColdCyclicContinuousBath
public import SKColdCyclicTerminalAction
public import SKColdRootRightPins

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

def inclusiveCyclicAction {r : ℕ} (h : ℝ) (P : ℝ→ℝ) (x : Fin (r+1)→ℝ) (y : PathP) : ℝ :=
  (h^2/2)*∑ i : Fin (r+1),∑ j : Fin (r+1),P (x j-x i)*(signP y (x i)*signP y (x j))

def distinctCyclicAction {r : ℕ} (h : ℝ) (P : ℝ→ℝ) (x : Fin (r+1)→ℝ) (y : PathP) : ℝ :=
  (h^2/2)*∑ i : Fin r,∑ j : Fin r,
    P (x j.castSucc-x i.castSucc)*(signP y (x i.castSucc)*signP y (x j.castSucc))

theorem distinctCyclicAction_exact (n : ℕ) {h β : ℝ} {x : Fin (n+2)→ℝ}
    (hx : regular h x) (K : ℝ→ℝ) (y : PathP) :
    distinctCyclicAction h (periodizedBath β K) x y =
      boolArrayAction (physicalCyclicArray n β h K) (fun i=>sampleP x y i.castSucc) := by
  unfold distinctCyclicAction boolArrayAction
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hx' : x j.castSucc-x i.castSucc=h*((j.val:ℝ)-i.val) := hx i.castSucc j.castSucc
  rw [hx']
  unfold physicalCyclicArray
  simp only [show sg (sampleP x y i.castSucc)=signP y (x i.castSucc) from rfl,
    show sg (sampleP x y j.castSucc)=signP y (x j.castSucc) from rfl]
  ring

theorem cyclic_duplicate_error {r : ℕ} (h β : ℝ) (hs : β=h*(r:ℝ)) {P : ℝ→ℝ} {B : ℝ}
    (hK : ∀ t,|P t|≤B) (x : Fin (r+1)→ℝ) (y : PathP) :
    |inclusiveCyclicAction h P x y-distinctCyclicAction h P x y| ≤
      (β*h+h^2/2)*B := by
  have hA (i j : Fin (r+1)) :
      |P (x j-x i)*(signP y (x i)*signP y (x j))|≤B := by
    simp only [abs_mul,signUnitP,mul_one]
    exact hK _
  refine (duplicatedTerminalAction_bound h B _ hA).trans_eq ?_
  rw [hs]
  ring

private theorem distinctCyclicAction_meas {r : ℕ} (h : ℝ) (P : ℝ→ℝ) (x : Fin (r+1)→ℝ) :
    Measurable (distinctCyclicAction h P x) := by
  unfold distinctCyclicAction
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.mul ((signCoordP _).mul (signCoordP _))

/-- Bounded actual cyclic quadrature with the duplicated terminal mark
removed. The only grid-identification input is the literal inclusive
rectangular sum in the original fixed-period window. -/
theorem distinct_cyclic_mesh_ratio_limit {ν : Measure PathP} [IsProbabilityMeasure ν]
    (g : Grid) (r : ℕ→ℕ) {β t : ℝ} (hsc : ∀ m,β=g.step m*r m)
    (x : ∀ m,Fin (r m+1)→ℝ)
    {u : ℕ→ℝ} (hu : Tendsto u atTop (𝓝 t)) (hr : ∀ᶠ m in atTop,t≤u m)
    {P : ℝ→ℝ} {B : ℝ} (hC : Continuous P) (hB : 0≤B) (hK : ∀ s,|P s|≤B)
    (hGrid : ∀ᶠ m in atTop,∀ y,
      freeMeshAction g m (β/2) P y=inclusiveCyclicAction (g.step m) P (x m) y) :
    Tendsto (fun m=>ratioP ν (fun y=>Real.exp (distinctCyclicAction (g.step m) P (x m) y))
      (fun y=>signP y 0*signP y (u m))) atTop
      (𝓝 (freeResponse ν (β/2) P (fun y=>signP y 0*signP y t))) := by
  let T := β/2
  let err (m : ℕ) := (β*g.step m+(g.step m)^2/2)*B
  have herr : Tendsto err atTop (𝓝 0) := by
    have he := ((g.fine.const_mul β).add ((g.fine.pow 2).div_const 2)).mul_const B
    simpa only [err,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_div,add_zero,zero_mul] using he
  have hErr : ∀ᶠ m in atTop,∀ y,
      |freeMeshAction g m T P y-distinctCyclicAction (g.step m) P (x m) y|≤err m := by
    filter_upwards [hGrid] with m hm y
    rw [hm y]
    exact cyclic_duplicate_error _ _ (hsc m) hK (x m) y
  have hA (y : PathP) : Tendsto (fun m=>distinctCyclicAction (g.step m) P (x m) y) atTop
      (𝓝 (freeAction T P y)) := by
    have h1 := boundedMeshAction_limit g T hC hB hK y
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using h1.sub herr)
      (by simpa only [add_zero] using h1.add herr)
    · filter_upwards [hErr] with m hm
      have he := (abs_le.mp (hm y)).2
      linarith only [he]
    · filter_upwards [hErr] with m hm
      have he := (abs_le.mp (hm y)).1
      linarith only [he]
  have hE (y : PathP) : Tendsto (fun m=>Real.exp (distinctCyclicAction (g.step m) P (x m) y))
      atTop (𝓝 (freeWeight T P y)) := (Real.continuous_exp.tendsto _).comp (hA y)
  have hW (m : ℕ) : Measurable (fun y=>Real.exp (distinctCyclicAction (g.step m) P (x m) y)) :=
    Real.measurable_exp.comp (distinctCyclicAction_meas _ _ _)
  have hBd : ∀ᶠ m in atTop,∀ y, Real.exp (distinctCyclicAction (g.step m) P (x m) y)≤
      Real.exp (meshLocalCap T B+1) := by
    filter_upwards [hErr,herr.eventually (gt_mem_nhds zero_lt_one),
      g.fine.eventually (gt_mem_nhds zero_lt_one)] with m hDm hSm hHm
    intro y
    apply Real.exp_le_exp.mpr
    have hp := boundedMeshAction_cap g T hB hK hHm.le y
    have hd := (abs_le.mp (hDm y)).1
    linarith only [hd,hSm,hp,le_abs_self (freeMeshAction g m T P y)]
  have hS (y : PathP) : Tendsto (fun m=>signP y (u m)) atTop (𝓝 (signP y t)) := by
    apply tendsto_const_nhds.congr'
    exact (bitRight y hu hr).mono (fun _ hm=>by simp only [signP,hm])
  unfold freeResponse ratioP
  refine Tendsto.div ?_ ?_ (freeWeight_pos hC.measurable hK T).ne'
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T B+1))
      (Eventually.of_forall fun m => ((hW m).mul ((signCoordP _).mul (signCoordP _))).aestronglyMeasurable)
      ?_ (integrable_const _) (Eventually.of_forall fun y => (hE y).mul ((hS y).const_mul _))
    exact hBd.mono fun m hm => Eventually.of_forall fun y=>by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,signUnitP,mul_one,mul_one,
        abs_of_nonneg (Real.exp_pos _).le]
      exact hm y
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T B+1))
      (Eventually.of_forall fun m => (hW m).aestronglyMeasurable)
      (hBd.mono fun m hm => Eventually.of_forall fun y=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]; exact hm y)
      (integrable_const _) (Eventually.of_forall hE)

end SKCold
end

#print axioms SKCold.distinctCyclicAction_exact
#print axioms SKCold.cyclic_duplicate_error
#print axioms SKCold.distinct_cyclic_mesh_ratio_limit
