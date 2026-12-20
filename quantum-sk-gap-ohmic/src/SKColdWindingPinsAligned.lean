module
public import SKColdRootRightPins

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold
open Winding Current

def rightSampleDisp (g : Grid) (m : ℕ) (t : ℝ) : ℤ :=
  ((sampleIndex g m t).val:ℤ)-(g.root m).val

theorem rightSampleDisp_time (g : Grid) (m : ℕ) (t : ℝ) :
    g.step m*(rightSampleDisp g m t:ℝ)=sampleTime g m t := by
  simp [rightSampleDisp,sampleTime,site]

/-- At simultaneous fixed-β meshes, right-hand cell selection at a
winding image is exactly translation by k r_m sites, not an
approximation or a relabeling of the literal root mark. -/
theorem winding_rightSampleDisp_eventually (g : Grid) (r : ℕ→ℕ)
    {β : ℝ} (hsc : ∀ m,β=g.step m*r m) (k : ℤ) (t : ℝ) :
    ∀ᶠ m in atTop,
      rightSampleDisp g m (t+(k:ℝ)*β) = windingSequence r (fun m=>rightSampleDisp g m t) k m := by
  filter_upwards [cellEvent g t,cellEvent g (t+(k:ℝ)*β)] with m h0 h1
  let h := g.step m
  let z := rightSampleDisp g m t
  let w := rightSampleDisp g m (t+(k:ℝ)*β)
  have hh : 0<h := g.pos m
  have e₀ : h*(z:ℝ)=sampleTime g m t := rightSampleDisp_time g m t
  have e₁ : h*(w:ℝ)=sampleTime g m (t+(k:ℝ)*β) := rightSampleDisp_time g m _
  change sampleTime g m t - h ≤ t ∧ t<sampleTime g m t at h0
  change sampleTime g m (t+(k:ℝ)*β)-h ≤ t+(k:ℝ)*β ∧
    t+(k:ℝ)*β<sampleTime g m (t+(k:ℝ)*β) at h1
  rw [←e₀] at h0
  rw [←e₁] at h1
  let d : ℤ := w-(z+k*(r m:ℤ))
  have ed : h*(d:ℝ)=h*(w:ℝ)-h*(z:ℝ)-(k:ℝ)*β := by
    simp only [d,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,hsc m,h]
    ring
  have hLow : (-1:ℝ)<(d:ℝ) := by
    apply (mul_lt_mul_iff_right₀ hh).mp
    rw [ed,mul_neg,mul_one]
    linarith only [h0.1,h1.2]
  have hHigh : (d:ℝ)<1 := by
    apply (mul_lt_mul_iff_right₀ hh).mp
    rw [ed,mul_one]
    linarith only [h0.2,h1.1]
  have hl : (-1:ℤ)<d := by exact_mod_cast hLow
  have hu : d<1 := by exact_mod_cast hHigh
  have hzero : d=0 := by omega
  have hEq : w=z+k*(r m:ℤ) := sub_eq_zero.mp hzero
  simpa only [w,z,windingSequence,mul_comm] using hEq

/-- Exact root and mark for each winding, with the ordinary physical
    sample approaching from the right as required by the path law. -/
theorem winding_exact_root_and_right_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (g : Grid) (r : ℕ→ℕ)
    {β : ℝ} (hsc : ∀ m,β=g.step m*r m) (T t : ℝ) (k : ℤ)
    {K : ℝ→ℝ} {B : ℝ} (hC : Continuous K) (hB : 0≤B) (hK : ∀ x,|K x|≤B) :
    (∀ᶠ m in atTop,
      site g m (sampleIndex g m (t+(k:ℝ)*β)) =
        g.step m*(windingSequence r (fun m=>rightSampleDisp g m t) k m:ℝ)) ∧
    Tendsto (fun m=>ENNReal.ofReal (freeMeshPairAt g m T Γ K (sampleIndex g m (t+(k:ℝ)*β))))
      atTop (𝓝 (ENNReal.ofReal (freeResponse μ T K (fun y=>signP y 0*signP y (t+(k:ℝ)*β))))) := by
  constructor
  · filter_upwards [winding_rightSampleDisp_eventually g r hsc k t] with m hm
    change sampleTime g m (t+(k:ℝ)*β)=_
    rw [←rightSampleDisp_time,hm]
  · exact freeMeshPairAt_limit prior g T _ (timeLimit g _)
      ((cellEvent g _).mono fun _ h=>h.2.le) hC hB hK

end SKCold
end

#print axioms SKCold.rightSampleDisp_time
#print axioms SKCold.winding_rightSampleDisp_eventually
#print axioms SKCold.winding_exact_root_and_right_limit
