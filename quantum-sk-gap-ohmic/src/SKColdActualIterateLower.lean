module
public import SKColdActualIterateMaps

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- The actual bounded free-window min clip, in the lower-atTop formulation
used by the physical fixed-depth induction. No positivity of either input
sequence is needed for the DCT itself. -/
theorem bounded_free_clip_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    (T s t : ℝ) (J : ℕ → ColdIterBath) (K : ColdIterBath)
    (hlower : ∀ x ε, 0<ε → ∀ᶠ n in atTop, K.val x-ε < (J n).val x) :
    Tendsto (fun n => freeResponse μ T (fun x => min ((J n).val x) (K.val x))
      (fun y => signP y s*signP y t)) atTop
      (𝓝 (freeResponse μ T K.val (fun y => signP y s*signP y t))) := by
  refine freeResponse_limit (B := 1) (M := 1) (fun n => (J n).property.1.min K.property.1)
    K.property.1 (fun n x => ?_) K.property.2 (fun x => ?_) T
    ((signCoordP s).mul (signCoordP t)) ?_
  · rw [abs_le]
    exact ⟨le_min (abs_le.mp ((J n).property.2 x)).1 (abs_le.mp (K.property.2 x)).1,
      (min_le_right _ _).trans (abs_le.mp (K.property.2 x)).2⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hp
    filter_upwards [hlower x ε hp] with n hn
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _))]
    have l : K.val x-ε < min ((J n).val x) (K.val x) := lt_min hn (by linarith)
    linarith
  · intro y
    rw [abs_mul,signUnitP,signUnitP,one_mul]

/-- At each fixed lag and accuracy the literal cofinal line update is
approximated by an actual free window containing both marks. -/
theorem freeLineUpdate_has_window {μ : Measure PathP} [IsProbabilityMeasure μ]
    (K : ColdIterBath) (t : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ T : ℕ, |t| < (T:ℝ) ∧ (physicalFreeLineUpdate μ K).val t-ε <
      freeResponse μ T K.val (fun y => signP y 0*signP y t) := by
  change ∃ T : ℕ, |t| < (T:ℝ) ∧
    (⨆ n : ℕ,containedFreeWindowResponse μ K n t)-ε <
      freeResponse μ T K.val (fun y => signP y 0*signP y t)
  let F := fun T : ℕ => containedFreeWindowResponse μ K T t
  have hg : ∃ T : ℕ,(⨆ n : ℕ, F n)-ε<F T := by
    by_contra! h
    have hx : (⨆ n : ℕ,F n)≤(⨆ n : ℕ,F n)-ε := ciSup_le h
    linarith
  obtain ⟨T,hT⟩ := hg
  by_cases htc : |t|<(T:ℝ)
  · exact ⟨T,htc,by simpa only [F,containedFreeWindowResponse,if_pos htc] using hT⟩
  · obtain ⟨T',hT'⟩ := exists_nat_gt |t|
    have hT₀ : (⨆ n : ℕ,F n)-ε<(-1:ℝ) := by
      simpa only [F,containedFreeWindowResponse,if_neg htc] using hT
    have hLo := (abs_le.mp (freePairResponse_abs_le_one (μ:=μ) (T':ℝ) 0 t
      K.property.1 K.property.2)).1
    exact ⟨T',hT',hT₀.trans_le hLo⟩

/-- Literal fixed-depth cold lower iteration for the conditioned original
telegraph circle and the containing-window free-line exhaustion. The only
remaining physical input in this composition is the stated actual crop
inequality. The bath inside the free window is the true min clip at depth j,
not an arbitrary new approximant. The depth and window are fixed before
taking β_n→∞, and no uncut circle convergence is assumed. -/
theorem actual_fixed_depth_cold_lower {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (β : ℕ → ℝ) (hβ : ∀ n,0<β n)
    (crop : ∀ j (T : ℕ) t, |t|<(T:ℝ) → ∀ᶠ n in atTop,
      freeResponse μ T (fun x => min ((physicalCircleIter prior hΓ (hβ n) j).val x)
        ((physicalFreeLineIter μ j).val x)) (fun y => signP y 0*signP y t) ≤
        (physicalCircleIter prior hΓ (hβ n) (j+1)).val t) :
    ∀ j t ε, 0<ε → ∀ᶠ n in atTop, (physicalFreeLineIter μ j).val t-ε <
      (physicalCircleIter prior hΓ (hβ n) j).val t := by
  intro j
  induction j with
  | zero =>
    intro t ε hε
    exact Eventually.of_forall fun n => by simpa [physicalFreeLineIter,physicalCircleIter,iterZeroBath] using hε
  | succ j ih =>
    intro t ε hε
    obtain ⟨T,hT,hGap⟩ := freeLineUpdate_has_window (μ := μ) (physicalFreeLineIter μ j) t (half_pos hε)
    let W := freeResponse μ T (physicalFreeLineIter μ j).val (fun y => signP y 0*signP y t)
    let Wn := fun n => freeResponse μ T (fun x =>
      min ((physicalCircleIter prior hΓ (hβ n) j).val x) ((physicalFreeLineIter μ j).val x))
      (fun y => signP y 0*signP y t)
    have hCl : Tendsto Wn atTop (𝓝 W) :=
      bounded_free_clip_limit (μ := μ) T 0 t (fun n => physicalCircleIter prior hΓ (hβ n) j)
        (physicalFreeLineIter μ j) ih
    have he : ∀ᶠ n in atTop,W-ε/2<Wn n := hCl (lt_mem_nhds (show W-ε/2<W by linarith))
    filter_upwards [he,crop j T t hT] with n h₁ h₂
    have hTlt : (physicalFreeLineIter μ (j+1)).val t-ε < W-ε/2 := by
      change (physicalFreeLineUpdate μ (physicalFreeLineIter μ j)).val t-ε/2 < W at hGap
      change (physicalFreeLineUpdate μ (physicalFreeLineIter μ j)).val t-ε < W-ε/2
      linarith only [hGap]
    exact hTlt.trans (h₁.trans_le h₂)

end SKCold
end
#print axioms SKCold.bounded_free_clip_limit
#print axioms SKCold.freeLineUpdate_has_window
#print axioms SKCold.actual_fixed_depth_cold_lower
