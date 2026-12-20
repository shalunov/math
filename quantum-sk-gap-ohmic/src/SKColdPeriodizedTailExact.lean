module
public import SKColdContinuousPeriodization

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

def centeredPeriod (β : ℝ) : Set ℝ := Ico (-(β/2)) (β/2)

def translateColdSet (d : ℝ) (A : Set ℝ) : Set ℝ :=
  (fun x : ℝ => x-d) ⁻¹' A

theorem translateColdSet_meas (d : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (translateColdSet d A) :=
  (measurable_id.sub_const d) hA

theorem translated_centered_disjoint {β : ℝ} (hβ : 0<β) {A : Set ℝ}
    (hA : A⊆centeredPeriod β) :
    Pairwise (Function.onFun Disjoint (fun k : ℤ => translateColdSet ((k:ℝ)*β) A)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hi := hA hx
  have hj := hA hy
  change -(β/2)≤x-(i:ℝ)*β ∧ x-(i:ℝ)*β<β/2 at hi
  change -(β/2)≤x-(j:ℝ)*β ∧ x-(j:ℝ)*β<β/2 at hj
  rcases lt_or_gt_of_ne hij with h|h
  · have hc : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
    nlinarith [mul_le_mul_of_nonneg_right hc hβ.le,hi.2,hj.1]
  · have hc : (j:ℝ)+1≤(i:ℝ) := by exact_mod_cast (show j + 1 ≤ i by omega)
    nlinarith [mul_le_mul_of_nonneg_right hc hβ.le,hj.2,hi.1]

theorem translated_centered_cover {β : ℝ} (hβ : 0<β) :
    (⋃ k : ℤ,translateColdSet ((k:ℝ)*β) (centeredPeriod β))=univ := by
  apply eq_univ_of_forall
  intro x
  let q : ℤ := ⌊x/β+1/2⌋
  have he : β*(x/β+1/2)=x+β/2 := by field_simp
  have hlo := mul_le_mul_of_nonneg_left (Int.floor_le (x/β+1/2)) hβ.le
  have hhi := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x/β+1/2)) hβ
  rw [he] at hlo hhi
  apply mem_iUnion.mpr
  refine ⟨q,?_⟩
  change -(β/2)≤x-(q:ℝ)*β ∧ x-(q:ℝ)*β<β/2
  dsimp [q]
  exact ⟨by linarith,by linarith⟩

theorem translated_centered_tail_subset {β L : ℝ} (hβ : 0<β) (hL : L<β/2) :
    (⋃ k : ℤ,translateColdSet ((k:ℝ)*β) (centeredPeriod β∩{x : ℝ | L < |x|}))⊆
      {x : ℝ | L < |x|} := by
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  change (-(β/2)≤x-(k:ℝ)*β ∧ x-(k:ℝ)*β<β/2) ∧ L < |x-(k:ℝ)*β| at hk
  change L < |x|
  by_cases hz : k=0
  · simpa only [hz,Int.cast_zero,zero_mul,sub_zero] using hk.2
  · rcases lt_or_gt_of_ne hz with h|h
    · have hc : (k:ℝ)≤-1 := by exact_mod_cast (show k≤-1 by omega)
      have ht := mul_le_mul_of_nonneg_right hc hβ.le
      have hh : x < -(β/2) := by linarith [hk.1.2]
      exact hL.trans (by rw [abs_of_neg (by linarith : x < 0)]; linarith)
    · have hc : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
      have ht := mul_le_mul_of_nonneg_right hc hβ.le
      have hh : β/2≤x := by linarith [hk.1.1]
      exact hL.trans_le (hh.trans (le_abs_self _))

theorem periodizedBath_summable_centered {β t : ℝ} (hβ : 0<β) {K : ℝ → ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ x,0≤K x)
    (hm : AntitoneOn K (Ici (0:ℝ))) (ht : t∈Icc (-(β/2)) (β/2)) :
    Summable (fun k : ℤ => K (t+(k:ℝ)*β)) := by
  apply (sampled_bath_real_summable (half_pos hβ) hI he hn hm).of_nonneg_of_le
    (fun k => hn _) (fun k => ?_)
  have hc : t∈Icc (-β/2) (β/2) := by simpa only [neg_div] using ht
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _)] using periodized_image_bound hβ he hn hm k hc

theorem translatedColdSet_lintegral (d : ℝ) {A : Set ℝ} (hA : MeasurableSet A) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x in A,F (x+d)) = ∫⁻ u in translateColdSet d A,F u := by
  rw [←lintegral_indicator hA,←lintegral_indicator (translateColdSet_meas d hA)]
  have hEq : A.indicator (fun x => F (x+d)) =
      fun x => (translateColdSet d A).indicator F (x+d) := by
    funext x
    have hkey : x+d∈translateColdSet d A ↔ x∈A := by
      simp only [translateColdSet,mem_preimage,add_sub_cancel_right]
    by_cases hx : x∈A
    · rw [indicator_of_mem hx,indicator_of_mem (hkey.mpr hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (not_congr hkey |>.mpr hx)]
  rw [hEq,lintegral_add_right_eq_self]

/-- Exact unfolded periodization on every centered measurable cut, including
both the full mass and the unsigned tail outside any fixed centered radius. -/
theorem periodizedBath_lintegral_unfold {β : ℝ} (hβ : 0<β)
    {K : ℝ → ℝ} (hM : Measurable K) (hI : Integrable K)
    (he : Function.Even K) (hn : ∀ x,0≤K x) (hm : AntitoneOn K (Ici (0:ℝ)))
    {A : Set ℝ} (hA : MeasurableSet A) (hAc : A⊆centeredPeriod β) :
    (∫⁻ x in A,ENNReal.ofReal (periodizedBath β K x)) =
      ∫⁻ x in ⋃ k : ℤ,translateColdSet ((k:ℝ)*β) A,ENNReal.ofReal (K x) := by
  have hEq : ∀ᵐ x ∂volume.restrict A,ENNReal.ofReal (periodizedBath β K x) =
      ∑' k : ℤ, ENNReal.ofReal (K (x+(k:ℝ)*β)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) hA] with x hx
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => hn _)
      (periodizedBath_summable_centered hβ hI he hn hm ⟨(hAc hx).1,(hAc hx).2.le⟩)
  have hf (k : ℤ) : AEMeasurable (fun x : ℝ => ENNReal.ofReal (K (x+(k:ℝ)*β))) (volume.restrict A) :=
    ((hM.comp (measurable_id.add_const ((k:ℝ)*β))).ennreal_ofReal).aemeasurable
  rw [lintegral_congr_ae hEq,lintegral_tsum hf,
    lintegral_iUnion (fun k : ℤ => translateColdSet_meas ((k:ℝ)*β) hA) (translated_centered_disjoint hβ hAc)]
  exact tsum_congr fun k => translatedColdSet_lintegral ((k:ℝ)*β) hA (ENNReal.ofReal ∘ K)

theorem periodizedBath_mass_exact {β : ℝ} (hβ : 0<β)
    {K : ℝ → ℝ} (hM : Measurable K) (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ x,0≤K x) (hm : AntitoneOn K (Ici (0:ℝ))) :
    (∫⁻ x in centeredPeriod β,ENNReal.ofReal (periodizedBath β K x)) =
      ∫⁻ x,ENNReal.ofReal (K x) := by
  rw [periodizedBath_lintegral_unfold hβ hM hI he hn hm (A:=centeredPeriod β) measurableSet_Ico (subset_refl _),
    translated_centered_cover hβ,Measure.restrict_univ]

theorem periodizedBath_tail {β L : ℝ} (hβ : 0<β) (hL : L<β/2)
    {K : ℝ → ℝ} (hM : Measurable K) (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ x,0≤K x) (hm : AntitoneOn K (Ici (0:ℝ))) :
    (∫⁻ x in centeredPeriod β∩{u : ℝ | L < |u|},ENNReal.ofReal (periodizedBath β K x))≤
      ∫⁻ x in {u : ℝ | L < |u|},ENNReal.ofReal (K x) := by
  have hA : MeasurableSet (centeredPeriod β∩{u : ℝ | L < |u|}) :=
    measurableSet_Ico.inter (measurableSet_lt measurable_const (by fun_prop : Measurable (fun u : ℝ => |u|)))
  rw [periodizedBath_lintegral_unfold hβ hM hI he hn hm hA inter_subset_left]
  exact lintegral_mono' (Measure.restrict_mono (translated_centered_tail_subset hβ hL) le_rfl) le_rfl

end SKCold.Winding
end
#print axioms SKCold.Winding.periodizedBath_mass_exact
#print axioms SKCold.Winding.periodizedBath_tail
