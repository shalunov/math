module
public import SKColdCoverEndpoints

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Winding Finset
open scoped ENNReal Classical
namespace SKCold

/-- The strict finite-circle susceptibility inherited from the actual
periodized free-line upper, including the critical mass-one endpoint.
The strict loss comes from local saturation at value 1, not a stronger
one-site or many-spin comparison. -/
theorem physicalCenteredCold_strict_mass {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) {C : ColdIterBath}
    (hC : Continuous C.val) (hI : Integrable C.val) (he : Function.Even C.val)
    (hn : ∀ t,0≤C.val t) (hm : AntitoneOn C.val (Ici (0:ℝ))) (hC0 : C.val 0=1)
    (hCβ : 0<C.val β)
    (hUpper : ∀ t∈centeredPeriod β,physicalCircleDepthSup prior hΓ β t≤periodizedBath β C.val t) :
    (∫ x,physicalCenteredCold prior hΓ β x)<∫ x,C.val x := by
  let P := periodizedBath β C.val
  let F := physicalCenteredCold prior hΓ β
  let A := centeredPeriod β
  let Q := A.indicator P
  have hP : Continuous P := periodizedBath_continuous hβ hC hI he hn hm
  have hPn (t : ℝ) : 0≤P t := tsum_nonneg (fun _ => hn _)
  have hP0 : 1<P 0 := by
    let f : ℤ→ℝ := fun k => C.val (0+(k:ℝ)*β)
    have hf : Summable f := periodizedBath_summable_centered hβ hI he hn hm
      ⟨by linarith,by linarith⟩
    have hl := hf.sum_le_tsum ({0,1}:Finset ℤ) (fun k _=>hn _)
    have heq : (∑ k∈({0,1}:Finset ℤ),f k)=1+C.val β := by
      simp [f,hC0]
    rw [heq] at hl
    change 1<∑' k,f k
    linarith
  let δ := (P 0-1)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hPc0 : ContinuousAt P (0:ℝ) := hP.continuousAt
  obtain ⟨r,hr,hrP⟩ := Metric.continuousAt_iff.mp hPc0 δ hδ
  let ρ : ℝ := min (r/2) (β/4)
  have hρ : 0<ρ := lt_min (half_pos hr) (by linarith)
  let D := Icc (-ρ) ρ
  have hDA : D⊆A := by
    intro x hx
    change -ρ≤x ∧ x≤ρ at hx
    have hρβ : ρ≤β/4 := min_le_right _ _
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let G := D.indicator (fun _ : ℝ => δ)
  have hGI : Integrable G :=
    (integrable_indicator_iff (s:=D) measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hGp : 0<∫ x,G x := by
    change 0<∫ x,D.indicator (fun _ : ℝ => δ) x
    rw [integral_indicator (s:=D) measurableSet_Icc,integral_const]
    have hD : volume.real D=2*ρ := by
      rw [show D=Icc (-ρ) ρ from rfl,Real.volume_real_Icc,max_eq_left (by linarith : 0≤ρ-(-ρ))]
      ring
    have hD' : (volume.restrict D).real univ=volume.real D := by
      rw [measureReal_def,Measure.restrict_apply_univ,measureReal_def]
    rw [hD',hD,smul_eq_mul]
    positivity
  have hFQ (x : ℝ) : F x+G x≤Q x := by
    by_cases hx : x∈D
    · have hxA := hDA hx
      have hrad : |x|≤ρ := abs_le.mpr hx
      have hxR : dist x 0<r := by
        rw [Real.dist_eq,sub_zero]
        have hρr : ρ≤r/2 := min_le_left _ _
        linarith
      have hPl := hrP hxR
      rw [Real.dist_eq,abs_lt] at hPl
      change (A.indicator (physicalCircleDepthSup prior hΓ β) x)+
        (D.indicator (fun _ : ℝ => δ) x)≤A.indicator P x
      rw [indicator_of_mem hx,indicator_of_mem hxA,indicator_of_mem hxA]
      have hFx : physicalCircleDepthSup prior hΓ β x≤1 :=
        (abs_le.mp ((depthSupBath (physicalCircleIterAt prior hΓ β)).property.2 x)).2
      dsimp [δ]
      dsimp [δ] at hPl
      linarith [hPl.1]
    · have hG : G x=0 := indicator_of_notMem hx _
      rw [hG,add_zero]
      by_cases hxA : x∈A
      · change A.indicator (physicalCircleDepthSup prior hΓ β) x≤A.indicator P x
        rw [indicator_of_mem hxA,indicator_of_mem hxA]
        exact hUpper x hxA
      · change A.indicator (physicalCircleDepthSup prior hΓ β) x≤A.indicator P x
        rw [indicator_of_notMem hxA,indicator_of_notMem hxA]
  have hFI : Integrable F := physicalCenteredCold_integrable prior hΓ β
  have hQI : Integrable Q := by
    obtain ⟨B,_hB,hPb⟩ := periodizedBath_uniform_bounded hβ hI he hn hm
    apply (integrable_indicator_iff (s:=A) measurableSet_Ico).mpr
    have hBI : IntegrableOn (fun _ : ℝ => B) A := integrableOn_const measure_Ico_lt_top.ne
    apply hBI.mono' hP.measurable.aestronglyMeasurable
    exact Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using hPb x)
  have hQn (x : ℝ) : 0≤Q x := by
    by_cases h : x∈A
    · simpa only [Q,indicator_of_mem h] using hPn x
    · simp only [Q,indicator_of_notMem h,le_refl]
  have hMass : (∫ x,Q x)=(∫ x,C.val x) := by
    have hEq : ENNReal.ofReal (∫ x,Q x)=ENNReal.ofReal (∫ x,C.val x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hQI (Eventually.of_forall hQn),
        ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)]
      have hF : (fun x => ENNReal.ofReal (Q x))=A.indicator (fun x => ENNReal.ofReal (P x)) := by
        funext x
        by_cases hx : x∈A
        · simp only [Q,indicator_of_mem hx]
        · simp only [Q,indicator_of_notMem hx,ENNReal.ofReal_zero]
      rw [hF,lintegral_indicator (s:=A) measurableSet_Ico]
      exact periodizedBath_mass_exact hβ C.property.1 hI he hn hm
    simpa only [ENNReal.toReal_ofReal (integral_nonneg hQn),ENNReal.toReal_ofReal (integral_nonneg hn)] using
      congrArg ENNReal.toReal hEq
  have hl := integral_mono (hFI.add hGI) hQI hFQ
  change (∫ x,F x+G x)≤∫ x,Q x at hl
  rw [integral_add hFI hGI,hMass] at hl
  change (∫ x,F x)<_
  linarith

end SKCold
end
#print axioms SKCold.physicalCenteredCold_strict_mass
