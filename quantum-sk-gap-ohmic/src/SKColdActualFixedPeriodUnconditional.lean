module
public import SKColdOriginalUpperFreeCrop

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold
open Winding Current

/-- Construct actual centered meshes of period beta; their outside
free reference spans exhaust linearly while the physical mesh vanishes. -/
def physicalPeriodGrid (β : ℝ) (hβ : 0<β) : Grid where
  edges := proofGridP.edges
  root := proofGridP.root
  step m := (β/2)*proofGridP.step m
  pos m := mul_pos (half_pos hβ) (proofGridP.pos m)
  fine := by simpa only [mul_zero] using proofGridP.fine.const_mul (β/2)
  left := (proofGridP.left.const_mul_atTop (half_pos hβ)).congr (fun _=> (mul_assoc _ _ _).symm)
  right := (proofGridP.right.const_mul_atTop (half_pos hβ)).congr (fun _=> (mul_assoc _ _ _).symm)

theorem physicalPeriodGrid_scale (β : ℝ) (hβ : 0<β) (m : ℕ) :
    β=(physicalPeriodGrid β hβ).step m*((2*(m+1):ℕ):ℝ) := by
  change β=(β/2)*((m:ℝ)+1)⁻¹*((2*(m+1):ℕ):ℝ)
  push_cast
  field_simp

/-- Exact fixed-period physical winding cover in the original conditioned
loop for every interior relative time. No finite shape or model bridge
is an extra premise. Only the source regularity and strict mass sufficient
conditions appear, and beta is still fixed. -/
theorem actual_fixed_period_cover
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ s,0≤K s) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ s,K s)<Γ)
    (ht : t∈Ioo (-β/2) (β/2)) :
    ENNReal.ofReal (physicalCyclicResponse μ β K t)≤∑' k : ℤ,freeWindowSup μ K (t+(k:ℝ)*β) := by
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  have hq (m : ℕ) : 0<q m := Nat.succ_pos m
  have hscl (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  apply actual_fixed_period_cover_from_upper_free_crop prior hΓ hβ hC hI he hp hm hs g q hq hscl ht
  intro k T
  filter_upwards [g.left.eventually (eventually_ge_atTop (T:ℝ)),
    g.right.eventually (eventually_ge_atTop (T:ℝ)),
    winding_rightSampleDisp_eventually g r hscl k t] with m hL hR hpin D
  let : NeZero (r m) := ⟨by have h:=hq m; dsimp [r]; omega⟩
  exact finite_line_crop_le_original_reference prior hΓ hp g m (r m) D T
    (windingSequence r (fun m=>rightSampleDisp g m t) k m) (sampleIndex g m (t+(k:ℝ)*β))
    hL hR (by
      change sampleTime g m (t+(k:ℝ)*β)=_
      rw [←rightSampleDisp_time,hpin])

end SKCold
end

#print axioms SKCold.actual_fixed_period_cover
