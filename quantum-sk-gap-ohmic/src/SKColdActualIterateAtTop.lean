module
public import SKColdActualIterateLower

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical
namespace SKCold

/-- Extend by an irrelevant zero bath at nonpositive β so the exact
β→+∞ comparison lives on the ordinary real filter, not one mesh subsequence. -/
def physicalCircleIterAt {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (β : ℝ) (j : ℕ) : ColdIterBath :=
  if hβ : 0<β then physicalCircleIter prior hΓ hβ j else iterZeroBath

def ActualColdClipCrop {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) : Prop :=
  ∀ j (T : ℕ) t, |t|<(T:ℝ) → ∀ᶠ β : ℝ in atTop,
    freeResponse μ T (fun x => min ((physicalCircleIterAt prior hΓ β j).val x)
      ((physicalFreeLineIter μ j).val x)) (fun y => signP y 0*signP y t) ≤
        (physicalCircleIterAt prior hΓ β (j+1)).val t

/-- Actual cold lower bound in the full real β filter at every fixed depth.
The sequence criterion here cannot shrink the intended scope: any failing
real filter yields its own arbitrarily large positive countersequence. -/
theorem actual_fixed_depth_cold_lower_atTop {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    (crop : ActualColdClipCrop prior hΓ) (j : ℕ) (t : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ β : ℝ in atTop, (physicalFreeLineIter μ j).val t-ε <
      (physicalCircleIterAt prior hΓ β j).val t := by
  let Good := fun β : ℝ => (physicalFreeLineIter μ j).val t-ε <
    (physicalCircleIterAt prior hΓ β j).val t
  change ∀ᶠ β : ℝ in atTop,Good β
  by_contra h
  have hf : ∃ᶠ β : ℝ in atTop, ¬Good β := by
    unfold Filter.Frequently
    simpa only [not_not] using h
  choose β hβ hBad using fun n : ℕ => frequently_atTop.mp hf ((n:ℝ)+1)
  have hPos (n : ℕ) : 0<β n := (by positivity : (0:ℝ)<(n:ℝ)+1).trans_le (hβ n)
  have hFine : Tendsto β atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    obtain ⟨N,hN⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc : (N:ℝ)≤(n:ℝ) := Nat.cast_le.mpr hn
    exact hN.trans (hc.trans ((by linarith : (n:ℝ)≤(n:ℝ)+1).trans (hβ n)))
  have hw (j' T : ℕ) (s : ℝ) (hs : |s|<(T:ℝ)) := (hFine.eventually (crop j' T s hs)).mono (fun n hn => by
    simpa only [physicalCircleIterAt,dif_pos (hPos n)] using hn)
  have he := actual_fixed_depth_cold_lower prior hΓ β hPos hw j t ε hε
  obtain ⟨n,hn⟩ := he.exists
  apply hBad n
  simpa only [Good,physicalCircleIterAt,dif_pos (hPos n)] using hn

def physicalLineDepthSup {μ : Measure PathP} [IsProbabilityMeasure μ] (t : ℝ) : ℝ :=
  ⨆ j : ℕ,(physicalFreeLineIter μ j).val t

def physicalCircleDepthSup {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (β t : ℝ) : ℝ :=
  ⨆ j : ℕ,(physicalCircleIterAt prior hΓ β j).val t

/-- The genuine finite-depth induction then gives the lower estimate between
the two physical iteration suprema. An independent fixed-point theorem may
identify these with C_{Γ,β} and C_Γ; it is not smuggled into this lemma. -/
theorem actual_depth_sup_cold_lower {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    (crop : ActualColdClipCrop prior hΓ) (t : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ β : ℝ in atTop, physicalLineDepthSup (μ:=μ) t-ε <
      physicalCircleDepthSup prior hΓ β t := by
  have hW : ∃ j : ℕ, physicalLineDepthSup (μ:=μ) t-ε/2 <
      (physicalFreeLineIter μ j).val t := by
    by_contra! hn
    have h := ciSup_le hn
    change physicalLineDepthSup (μ:=μ) t≤physicalLineDepthSup (μ:=μ) t-ε/2 at h
    linarith
  obtain ⟨j,hj⟩ := hW
  filter_upwards [actual_fixed_depth_cold_lower_atTop prior hΓ crop j t (half_pos hε)] with β hβ
  have hBd : BddAbove (range fun k : ℕ => (physicalCircleIterAt prior hΓ β k).val t) := by
    refine ⟨1,?_⟩
    rintro v ⟨k,rfl⟩
    exact (abs_le.mp ((physicalCircleIterAt prior hΓ β k).property.2 t)).2
  have hS : (physicalCircleIterAt prior hΓ β j).val t≤physicalCircleDepthSup prior hΓ β t :=
    le_ciSup hBd j
  exact (show physicalLineDepthSup (μ:=μ) t-ε < (physicalCircleIterAt prior hΓ β j).val t by linarith).trans_le hS

end SKCold
end

#print axioms SKCold.actual_fixed_depth_cold_lower_atTop
#print axioms SKCold.actual_depth_sup_cold_lower
