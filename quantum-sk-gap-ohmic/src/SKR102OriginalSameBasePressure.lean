module
public import SKBasePhysicalEscape
public import SKCanonicalFixedMarkContact
public import SKLeftRingHoeffding
public import SKFDirac

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SK
open SKPressureContact ScalarCascade

theorem original_zero_shifted_mark (β : ℝ) (D : Kern) :
    shiftedMark (β^2/4) (0:Kern) D=ringField β 1 D := by
  simp [shiftedMark,ringField,circleScale]

/-- The exact original pressure upper, at one fixed temperature, is the
outer part of the base gate when the inner Wick equality is already known. -/
theorem original_base_optimizer_of_pressure_upper {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (D : Kern) (hTouch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D))
    (hUpper : ampLimit Γ β 1≤ringFree Γ β (ringField β 1 D)-circleScale β 1*‖D‖^2) :
    D∈optimizerSet β (physicalF Γ β) 0 := by
  have p := marked_pressure_limit hg hb (physicalF_exact hg hb) 0
  change Tendsto (fun n=>ampPress n Γ β 1) atTop (𝓝 (envelope β (physicalF Γ β) 0)) at p
  have ee := tendsto_nhds_unique (amp_converges hg hb one_pos) p
  change contactValue β (physicalF Γ β) 0 D=_
  rw [←ee]
  unfold contactValue
  rw [original_zero_shifted_mark]
  have sc : circleScale β 1=β^2/4 := by simp [circleScale]
  rw [sc] at hUpper
  have low := actual_amp_one_lower_of_ring_touch hg hb D hTouch
  rw [sc] at low
  rw [le_antisymm (contact_ring_upper hg hb (ringField β 1 D)) hTouch]
  exact le_antisymm low hUpper

/-- In the genuine strict one-site regime Wick equality follows from
the actual ferromagnetic row and column bounds, independently of the
many-spin optimizer claim. The only outer input here is one original
pressure upper at the same D. -/
theorem original_base_gate_from_strict_rows_and_pressure_upper {Γ β : ℝ}
    (hg : 0<Γ) (hb : 0<β) (D : Kern)
    (hPos : ∀ᵐ y ∂clock2,0≤ringField β 1 D y)
    {d : ℝ} (hd : 0≤d) (hs : β*d<1)
    (hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β (ringField β 1 D) (x,y) ∂clock)≤d)
    (hc : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β (ringField β 1 D) (x,y) ∂clock)≤d)
    (hUpper : ampLimit Γ β 1≤ringFree Γ β (ringField β 1 D)-circleScale β 1*‖D‖^2) :
    D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) := by
  have hTouch := (ProjectedOverlap.actual_corrected_strict_ferromagnetic hg hb _ hPos hd hs hr hc).ge
  exact ⟨original_base_optimizer_of_pressure_upper hg.le hb D hTouch hUpper,hTouch⟩

/-- The exact Pass12/13 value comparison at zero scalar law is the inner,
not the outer, contact. The argument uses the original continuum scalar
price at the same corrected mark as the sampled original optimizer. -/
theorem original_base_gate_of_same_zero_scalar {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {D : Kern} (hOpt : D∈optimizerSet β (physicalF Γ β) 0)
    (hZero : continuumPrice Γ β (shiftedMark (β^2/4) 0 D) (Measure.dirac zeroEdge)≤
      physicalF Γ β (shiftedMark (β^2/4) 0 D)) :
    D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) := by
  rw [zero_continuum_price hg hb,original_zero_shifted_mark] at hZero
  exact ⟨hOpt,hZero⟩

/-- At a genuine scalar contact, it suffices for a *single* admissible
minimizer to have top zero. This forces the law itself to be Dirac
without assuming that every minimizing law uses the same top. -/
theorem original_admissible_top_zero_is_dirac {β : ℝ} {hb : 0<β} {D : Kern}
    {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    (h : AdmissibleTop hb D α z) (hZero : z.val=0) : α=Measure.dirac zeroEdge := by
  have he : (id : ↥Band→↥Band) =ᵐ[α] (fun _=>zeroEdge) := by
    filter_upwards [Measure.support_mem_ae (μ:=α)] with u hu
    apply Subtype.ext
    exact le_antisymm ((h.2.1 u hu).2.trans_eq hZero) (h.2.1 u hu).1
  have eq : α.map (id : ↥Band→↥Band)=α.map (fun _ : ↥Band=>zeroEdge) :=
    Measure.map_congr he
  rwa [Measure.map_id,Measure.map_const,measure_univ,one_smul] at eq

theorem original_base_gate_of_one_contact_minimizer_at_zero {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) {D : Kern} {α : Measure ↥Band} [IsProbabilityMeasure α]
    {z : ↥Band} (hOpt : D∈optimizerSet β (physicalF Γ β) 0)
    (hTop : AdmissibleTop hb D α z) (hZero : z.val=0)
    (hVal : continuumPrice Γ β (shiftedMark (β^2/4) 0 D) α=physicalF Γ β (shiftedMark (β^2/4) 0 D)) :
    D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) := by
  rw [original_admissible_top_zero_is_dirac hTop hZero] at hVal
  exact original_base_gate_of_same_zero_scalar hg hb hOpt hVal.le

/-- The source's mark-removal step, with the perturbed quadratic coefficient
included. It consumes genuine global diagonal witnesses and a vanishing
zero-scalar contact error at their *own* shifted marks. No replacement of
a sampled optimizer by a different trial kernel and no uniform-in-β
selection premise is used. -/
theorem original_base_gate_of_vanishing_marked_zero_scalar {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) {D : Kern} {K V : ℕ→Kern} {a e : ℕ→ℝ}
    (hK : Tendsto K atTop (𝓝 0)) (hV : Tendsto V atTop (𝓝 D))
    (ha : Tendsto a atTop (𝓝 (β^2/4))) (he : Tendsto e atTop (𝓝 0))
    (hOpt : ∀ j (Y : Kern),
      physicalF Γ β (shiftedMark (a j) (K j) Y)-a j*‖Y‖^2 ≤
        physicalF Γ β (shiftedMark (a j) (K j) (V j))-a j*‖V j‖^2)
    (hZero : ∀ j,
      continuumPrice Γ β (shiftedMark (a j) (K j) (V j)) (Measure.dirac zeroEdge)≤
        physicalF Γ β (shiftedMark (a j) (K j) (V j))+e j) :
    D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) := by
  let F := physicalF Γ β
  let A := ringFree Γ β
  let b := β^2/4
  let X := shiftedMark b 0 D
  let x := fun j=>shiftedMark (a j) (K j) (V j)
  have fx : Continuous F := corrected_cont hg hb (physicalF_exact hg hb)
  have ax : Continuous A := ring_continuous hg hb
  have hShift {Z : ℕ→Kern} {Y : Kern} (hZ : Tendsto Z atTop (𝓝 Y)) :
      Tendsto (fun j=>shiftedMark (a j) (K j) (Z j)) atTop (𝓝 (shiftedMark b 0 Y)) := by
    unfold shiftedMark
    exact hK.add ((ha.const_mul 2).smul hZ)
  have hx : Tendsto x atTop (𝓝 X) := hShift hV
  have hl : Tendsto (fun j=>F (x j)-a j*‖V j‖^2) atTop (𝓝 (F X-b*‖D‖^2)) :=
    (fx.continuousAt.tendsto.comp hx).sub (ha.mul (hV.norm.pow 2))
  have h0 (Y : Kern) : contactValue β F 0 Y≤contactValue β F 0 D := by
    have hy := hShift (tendsto_const_nhds (x:=Y) (f:=atTop))
    have hyl : Tendsto (fun j=>F (shiftedMark (a j) (K j) Y)-a j*‖Y‖^2)
        atTop (𝓝 (F (shiftedMark b 0 Y)-b*‖Y‖^2)) :=
      (fx.continuousAt.tendsto.comp hy).sub (ha.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hyl hl (Eventually.of_forall fun j=>hOpt j Y)
  have hUpper : A X≤F X := by
    apply le_of_tendsto_of_tendsto (ax.continuousAt.tendsto.comp hx)
      (by simpa only [add_zero] using (fx.continuousAt.tendsto.comp hx).add he)
    filter_upwards with j
    have hj := hZero j
    rw [zero_continuum_price hg hb] at hj
    exact hj
  refine ⟨?_,?_⟩
  · change contactValue β F 0 D=envelope β F 0
    exact le_antisymm ((le_ciSup (contact_bdd hg hb (physicalF_exact hg hb) 0) D))
      (ciSup_le h0)
  · simpa only [X,b,F,A,original_zero_shifted_mark] using hUpper

/-- In the bounded hot regime the single genuine original maximizing
diagonal cannot escape the strict canonical contact, owing to an exact
global Hoeffding ceiling, rather than the unproved arbitrary-temperature
basin entry. The Wick contact is on this same physical ring mark. -/
theorem original_base_gate_of_global_hoeffding {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (hot : β^2<2) {D : Kern}
    (hFixed : ringFixed Γ β (ringField β 1 D) D)
    (hTouch : physicalF Γ β (ringField β 1 D)=ringFree Γ β (ringField β 1 D)) :
    D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) := by
  obtain ⟨Y,hy,_⟩ := amp_attains_upper hg hb one_pos
  have hY : Y∈optimizerSet β (physicalF Γ β) 0 := by
    simpa only [ampCenters,one_mul,div_one] using hy
  obtain ⟨Z,hz,hMax⟩ := (contact_iff_dual hg hb (physicalF_exact hg hb) 0 Y).mp hY
  let a := circleScale β 1
  have ha : a=β^2/4 := by simp [a,circleScale]
  have hap : 0<a := by rw [ha]; positivity
  have ha2 : 0<1-2*a := by rw [ha]; linarith
  let δ : ℝ := a*(1-2*a)
  have hδ : 0<δ := mul_pos hap ha2
  obtain ⟨hEq,_⟩ := actual_amp_one_base_optimizer_no_local_escape hg hb D hTouch Z hMax hδ (by
    let X := ringField β 1 D
    let U : Kern := (2*a) • ((Z:Kern)-D)
    change ringFree Γ β (X+U)-ringFree Γ β X-inner ℝ U D≤(a-δ)*‖(Z:Kern)-D‖^2
    have b := exact_ring_hoeffding_ceiling hg hb hFixed (X+U)
    rw [show X+U-X=U by abel] at b
    have e : (1/2:ℝ)*‖U‖^2=(a-δ)*‖(Z:Kern)-D‖^2 := by
      unfold U δ
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*a)]
      ring
    linarith only [b,e])
  exact ⟨(hz.symm.trans hEq) ▸ hY,hTouch.ge⟩

end SK
end
end

#print axioms SK.original_base_optimizer_of_pressure_upper
#print axioms SK.original_base_gate_from_strict_rows_and_pressure_upper
#print axioms SK.original_base_gate_of_same_zero_scalar
#print axioms SK.original_admissible_top_zero_is_dirac
#print axioms SK.original_base_gate_of_one_contact_minimizer_at_zero
#print axioms SK.original_base_gate_of_vanishing_marked_zero_scalar
#print axioms SK.original_base_gate_of_global_hoeffding
