module
public import SKColdFixedBathPhysicalLimit
public import SKColdFixedBathMeshMass

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold
open Winding Current

private theorem rightSampleDisp_eventually_floor (g : Grid) (t : ℝ) :
    ∀ᶠ m in atTop,rightSampleDisp g m t=⌊t/(g.step m)⌋+1 := by
  filter_upwards [cellEvent g t] with m hm
  let z := rightSampleDisp g m t
  have hEq : sampleTime g m t=g.step m*(z:ℝ) := (rightSampleDisp_time g m t).symm
  have hCell : t∈Ico (sampleTime g m t-g.step m) (sampleTime g m t) := hm
  rw [hEq] at hCell
  have heq : t∈{x : ℝ | ⌊x/(g.step m)⌋+1=z} := by
    rw [renewal_step_cell (g.pos m) z]
    have ha : g.step m*((z:ℝ)-1)=g.step m*(z:ℝ)-g.step m := by ring
    rwa [ha]
  exact heq.symm

/-- For a fixed bath in the strict source margin, the actual original
centered circle covariance has a total mass bound independent of β.
The purely analytic mesh bound is exactly unfolded and the normalized
continuum circle is reached by Fatou. No line output assumption. -/
theorem physicalFixedBath_uniform_circle_mass {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ℝ→ℝ)
    (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ B : ℝ≥0∞, B≠∞ ∧ ∀ β>0,
      (∫⁻ t in centeredPeriod β,ENNReal.ofReal (physicalCyclicResponse μ β K t))≤B := by
  obtain ⟨h₀,hh₀,B,hB,hMass⟩ := physicalRenewal_uniform_mass_centered hΓ hI he hp hm hs
  obtain ⟨h₁,hh₁,hExp⟩ := physicalLineCut_majorant_all_fine hΓ prior hI he hp hm hs
  refine ⟨B,hB,?_⟩
  intro β hβ
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let hr (m : ℕ) : 0<r m := by dsimp [r,q]; omega
  have hq (m : ℕ) : 0<q m := Nat.succ_pos m
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  let A := centeredPeriod β
  let z (t : ℝ) (m : ℕ) : ℤ := ⌊t/(g.step m)⌋+1
  let F (m : ℕ) (t : ℝ) : ℝ≥0∞ := windingCircleMesh g r hr Γ K (z t) m
  have hF (m : ℕ) : Measurable (F m) := by
    have hmz : Measurable (fun t : ℝ => z t m) :=
      (Int.measurable_floor.comp (measurable_id.div_const (g.step m))).add_const 1
    let W := fun k : ℤ=>windingCircleMesh g r hr Γ K (fun _=>k) m
    change Measurable (W ∘ fun t : ℝ=>z t m)
    exact (Measurable.of_discrete (f:=W)).comp hmz
  have hint : ∀ᵐ t ∂(volume.restrict A),t∈Ioo (-(β/2)) (β/2) := by
    have hAe : ∀ᵐ t : ℝ ∂volume,t≠-(β/2) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet A from measurableSet_Ico),
      ae_restrict_of_ae hAe] with t ht hno
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hno),ht.2⟩
  have hL : ∀ᵐ t ∂volume.restrict A,
      Tendsto (fun m=>F m t) atTop (𝓝 (ENNReal.ofReal (physicalCyclicResponse μ β K t))) := by
    filter_upwards [hint] with t ht
    apply (actual_cyclic_winding_continuum prior hΓ hβ hC hI he hp hm g q hq hsc
      (by simpa only [neg_div] using ht)).congr'
    filter_upwards [rightSampleDisp_eventually_floor g t] with m hZ
    let W := fun k : ℤ=>windingCircleMesh g r hr Γ K (fun _=>k) m
    exact congrArg W hZ
  have hb : ∀ᶠ m in atTop,(∫⁻ t in A,F m t)≤B := by
    filter_upwards [g.fine.eventually (gt_mem_nhds hh₀),g.fine.eventually (gt_mem_nhds hh₁)]
      with m hFine hFine'
    let : NeZero (r m) := ⟨(hr m).ne'⟩
    let h := g.step m
    let H := physicalRenewal Γ K h
    have hs' : (∫⁻ t in A,∑' k : ℤ,H ((⌊t/h⌋+1)+(r m:ℤ)*k)/ENNReal.ofReal h)≤B :=
      (centered_renewal_winding_lintegral (g.pos m) hβ (hsc m) H).trans_le
        (hMass h (g.pos m) hFine.le).2
    refine (lintegral_mono (fun t => ?_)).trans hs'
    have hcover := windingCircleMesh_cover g r hr hΓ hI he hp hm (z t) m
    apply hcover.trans
    apply ENNReal.tsum_le_tsum
    intro k
    change fixedWindingLine g r hr Γ K (windingSequence r (z t) k) m≤
      H (windingSequence r (z t) k m)/ENNReal.ofReal h
    apply iSup_le
    intro D
    exact hExp h (g.pos m) hFine'.le (r m) D (windingSequence r (z t) k m)
  calc
    (∫⁻ t in A,ENNReal.ofReal (physicalCyclicResponse μ β K t)) =
        ∫⁻ t in A,liminf (fun m=>F m t) atTop :=
      lintegral_congr_ae (hL.mono fun _ ht=>ht.liminf_eq.symm)
    _ ≤ liminf (fun m=>∫⁻ t in A,F m t) atTop := lintegral_liminf_le hF
    _ ≤ B := liminf_le_of_frequently_le' hb.frequently

end SKCold
end
#print axioms SKCold.physicalFixedBath_uniform_circle_mass
