module
public import SKColdActualFixedPeriodCover

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

private def leadWind (M : ℕ) (f : ℤ→ℝ≥0∞) : ℝ≥0∞ :=
  (∑ k∈Finset.range M,f (k:ℤ)) + (∑ k∈Finset.range M,f (-((k:ℤ)+1)))

private theorem eN_split (M : ℕ) (f : ℕ→ℝ≥0∞) :
    (∑' k : ℕ,f k) = (∑ k∈Finset.range M,f k)+∑' k : ℕ,f (M+k) := by
  simpa only [Nat.add_comm] using
    (Summable.sum_add_tsum_nat_add' (f:=f) (k:=M) ENNReal.summable).symm

private theorem line_wind_split (M : ℕ) (f : ℤ→ℝ≥0∞) :
    (∑' k : ℤ,f k)=leadWind M f+
      ((∑' k : ℕ,f ((M+k:ℕ):ℤ))+(∑' k : ℕ,f (-(((M+k:ℕ):ℤ)+1)))) := by
  rw [tsum_of_nat_of_neg_add_one (f:=f) ENNReal.summable ENNReal.summable]
  rw [eN_split M (fun k : ℕ=>f (k:ℤ)),eN_split M (fun k : ℕ=>f (-((k:ℤ)+1)))]
  unfold leadWind
  ac_rfl

private theorem more_negative_tail_le (M : ℕ) (f : ℤ→ℝ≥0∞) :
    (∑' k : ℕ,f (-(((M+k:ℕ):ℤ)+1))) ≤ ∑' k : ℕ,f (-((M+k:ℕ):ℤ)) := by
  have h := eN_split 1 (fun k : ℕ=>f (-((M+k:ℕ):ℤ)))
  have e (k : ℕ) : -(((M+k:ℕ):ℤ)+1) = -((M+(1+k):ℕ):ℤ) := by push_cast;ring
  simp_rw [e]
  rw [h]
  exact le_add_of_nonneg_left (show (0:ℝ≥0∞)≤_ from zero_le)

/-- Fixed heads only need one-sided physical control; the true winding
tail remains uniformly summable, so a lower crop is not necessary
for the upper weighted cover. -/
theorem continuum_cover_of_fixed_upper_images {lim : ℝ≥0∞}
    {A : ℕ→ℝ≥0∞} {F : ℕ→ℤ→ℝ≥0∞} {G : ℤ→ℝ≥0∞}
    (hA : Tendsto A atTop (𝓝 lim))
    (hcover : ∀ᶠ m in atTop,A m≤∑' k : ℤ,F m k)
    (hImage : ∀ (k : ℤ) (ε : ℝ≥0∞),0<ε → ∀ᶠ m in atTop,F m k≤G k+ε)
    (hTail : ∀ ε : ℝ≥0∞,0<ε → ∃ M : ℕ,∀ᶠ m in atTop,
      (∑' k : ℕ,F m ((M+k:ℕ):ℤ))+(∑' k : ℕ,F m (-((M+k:ℕ):ℤ)))≤ε) :
    lim≤∑' k : ℤ,G k := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let η : ℝ≥0∞ := (ε:ℝ≥0∞)/2
  have hη : 0<η := ENNReal.div_pos_iff.mpr ⟨by exact_mod_cast hε.ne',by norm_num⟩
  obtain ⟨M,hM⟩ := hTail η hη
  let C : ℝ≥0∞ := 2*((M:ℝ≥0∞)+1)
  let δ := η/C
  have hCp : C≠0 := by simp [C]
  have hCf : C≠∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top M,by norm_num⟩)
  have hδ : 0<δ := ENNReal.div_pos_iff.mpr ⟨hη.ne',hCf⟩
  have hδC : δ*C=η := ENNReal.div_mul_cancel hCp hCf
  have hp : ∀ᶠ m in atTop,∀ k∈Finset.range M,F m (k:ℤ)≤G (k:ℤ)+δ :=
    (Finset.eventually_all _).2 (fun k _=>hImage k δ hδ)
  have hn : ∀ᶠ m in atTop,∀ k∈Finset.range M,F m (-((k:ℤ)+1))≤G (-((k:ℤ)+1))+δ :=
    (Finset.eventually_all _).2 (fun k _=>hImage (-((k:ℤ)+1)) δ hδ)
  have hX : lim≤leadWind M G+(η+η) := by
    apply le_of_tendsto hA
    filter_upwards [hcover,hM,hp,hn] with m hCov hT ip ineg
    have hh : leadWind M (F m)≤leadWind M G+η := by
      calc
        _ ≤ leadWind M G+δ*(2*(M:ℝ≥0∞)) := by
          unfold leadWind
          have hpos := Finset.sum_le_sum ip
          have hneg := Finset.sum_le_sum ineg
          refine (add_le_add hpos hneg).trans_eq ?_
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,nsmul_eq_mul]
          ring
        _ ≤ leadWind M G+η := by
          rw [← hδC]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le) zero_le) zero_le)
    calc
      _ ≤ _ := hCov
      _ = _ := line_wind_split M (F m)
      _ ≤ (leadWind M G+η)+η := add_le_add hh
        ((add_le_add le_rfl (more_negative_tail_le M (F m))).trans hT)
      _ = _ := add_assoc _ _ _
  have hE : η+η=(ε:ℝ≥0∞) := by
    exact ENNReal.add_halves _
  rw [hE] at hX
  exact hX.trans (add_le_add (by rw [line_wind_split M G]; exact le_add_of_nonneg_right zero_le) le_rfl)

end SKCold
end

#print axioms SKCold.continuum_cover_of_fixed_upper_images
