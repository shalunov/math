module

public import SKAnchored19
public import SKR102OriginalGenericSelectionFromPartition
public import SKClonePrimalMarkedSampledCap

@[expose] public section


/- SKGibbs19 -/

noncomputable section
open Micro Set Filter MeasureTheory Finset WardSpectral
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical Topology BigOperators

namespace SK.Slab18
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
variable {n m : ℕ} {β s : ℝ}

def nativeSlabAmplitude (m : ℕ) (c : ℝ) (i : Fin (m+1)) : ℝ :=
  if i=0 then c else 1

/-- Identification at the literal original path coefficient: the two
guarded positive calendars, absolute site labels, continuation spin,
and shared occupation index are the same on both sides. -/
theorem massTrace_eq_native_scalar_sum (hn : 0<n) (Γ : ℝ)
    (hs : 0<s) (ht : s<β) (G : Sample n) (a w : Fin (m+1)→ℝ)
    (hw : ∀ i,0<w i) (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (c r : ℝ) :
    massTrace hn Γ hs ht G a w hw U c r =
      SK.r102ClosedTwoSlabScalarSum Γ β s
        (SK.r102ReplicatedOriginalTwoSlabWord hn hs ht hw U
          (fun i=>r102ProbeCoupling β (a i) (w i))
          (nativeSlabAmplitude m c) (nativeSlabAmplitude m r) G) := by
  rw [calibrated_sum]
  rfl

end SK.Slab18
end

noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped ENNReal InnerProductSpace lp Classical
namespace SK.Slab19
open PhysicalRenewal.Mehl Next17 Slab18
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {n m : ℕ} {Γ β b : ℝ}

theorem anchored_calibration (hn : 0<n) (hg : 0≤Γ) (hb : 0<β) (h : b ∈ Ioo (0:ℝ) 1)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (ha : ∀ i,0<a i) (hw : ∀ i,0<w i)
    (U : FiniteBathFock (Mode n m) ≃ₗᵢ[ℝ] FiniteBathSpatial (Mode n m))
    (hs : 0<β*b) (ht : β*b<β)
    (ε : ℝ) :
    let c₀ := 1+ε*(1-b)
    let c₁ := 1+ε*(0-b)
    let K := fun t : ℝ => aux hb a w + (a 0*t^2) • probeMark hb (w 0)
    let C := freeFactor n Γ β w
    (massTrace hn Γ hs ht G a w hw U c₀ c₀).toReal = C * volumeZ Γ β 1 0 (K c₀) G ∧
    (massTrace hn Γ hs ht G a w hw U c₁ c₁).toReal = C * volumeZ Γ β 1 0 (K c₁) G ∧
    (massTrace hn Γ hs ht G a w hw U c₀ c₁).toReal = C * volumeZ Γ β 1 0 (shift hb a w b ε) G := by
  have expand (c r : ℝ) : massTrace hn Γ hs ht G a w hw U c r =
      wordMass hn Γ hb h G a w hw U c r :=
    massTrace_eq_native_scalar_sum hn Γ hs ht G a w hw U c r
  simp only [expand,zero_sub]
  simpa only [r102SlabStaticMark,r102SlabCouplingFactor,if_true,show (1 : Fin 2) ≠ 0 by decide,if_false]
    using anchored_words hn hg hb h G a w ha hw U ε

/-- The normal-ordered spectral realization, with an explicit self-adjoint
operator on each side and the genuine finite positive bath at the given sample. -/
theorem anchored_spectra (hn : 0<n) (hg : 0≤Γ) (hb : 0<β) (h : b ∈ Ioo (0:ℝ) 1)
    (G : Sample n) (a w : Fin (m+1) → ℝ) (ha : ∀ i,0<a i) (hw : ∀ i,0<w i)
    (ε : ℝ) :
    let c₀ := 1+ε*(1-b)
    let c₁ := 1+ε*(0-b)
    let K := fun t : ℝ => aux hb a w + (a 0*t^2) • probeMark hb (w 0)
    let C := freeFactor n Γ β w
    ∃ (b₀ b₁ : Frame17 n m) (E₀ E₁ : Index n m → ℝ),
      IsSelfAdjoint (Slab18.ham b₀ E₀) ∧ IsSelfAdjoint (Slab18.ham b₁ E₁) ∧
      spectral Γ β G a w c₀ b₀ E₀ ∧ spectral Γ β G a w c₁ b₁ E₁ ∧
      (∑' i,Real.exp (-β*E₀ i)) = C * volumeZ Γ β 1 0 (K c₀) G ∧
      (∑' j,Real.exp (-β*E₁ j)) = C * volumeZ Γ β 1 0 (K c₁) G ∧
      HasSum (mixedWeight β (β*b) b₀ b₁ E₀ E₁)
        (C * volumeZ Γ β 1 0 (shift hb a w b ε) G) := by
  intro c₀ c₁ K C
  obtain ⟨U,f,E,_,F,T⟩ := measured_traces hn hg β G a w hw
  have hs := mul_pos hb h.1
  have ht : β*b<β := (mul_lt_mul_of_pos_left h.2 hb).trans_eq (mul_one _)
  obtain ⟨e₀,e₁,e₂⟩ := anchored_calibration hn hg hb h G a w ha hw U hs ht ε
  obtain ⟨_,p₀,p₁,p₂⟩ := T _ hs ht c₀ c₁
  refine ⟨_,_,_,_,(F c₀).2,(F c₁).2,(F c₀).1,(F c₁).1,p₀.trans e₀,p₁.trans e₁,?_⟩
  rw [←e₂]
  exact p₂

end SK.Slab19
end

/- SKExact19 -/
noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped ENNReal InnerProductSpace lp Classical
namespace SK.Slab19
open PhysicalRenewal.Mehl Next17 Slab18
set_option maxHeartbeats 1200000
variable {n m : ℕ} {Γ β b : ℝ}

/-- Anchored instance of the full simultaneous physical trace statement.
The three comparisons use one free partition and one original sample.
Both oscillator multipliers are signed. -/
theorem anchored_finite_slab (hn : 0<n) (hg : 0≤Γ) (hb : 0<β)
    (g : Sample n) (a w : Fin (m+1) → ℝ) (ha : ∀ i,0<a i) (hw : ∀ i,0<w i)
    (b ε : ℝ) (h : b∈Ioo (0:ℝ) 1) :
    let s := β*b
    let c₀ := 1+ε*(1-b)
    let c₁ := 1+ε*(0-b)
    let c := fun x => if x ∈ Ioc (0:ℝ) b then c₀ else c₁
    let B := ∑ i : Fin m, a i.succ • probeMark hb (w i.succ)
    let K := fun t : ℝ => B + (a 0*t^2) • probeMark hb (w 0)
    let C := freeFactor n Γ β w
    ∃ (M : Kern) (b₀ b₁ : Frame17 n m) (E₀ E₁ : Index n m → ℝ),
      (∀ᵐ v ∂clock2, M v = B v + a 0 * oscillator β (w 0) v * (c v.1*c v.2)) ∧
      spectral Γ β g a w c₀ b₀ E₀ ∧ spectral Γ β g a w c₁ b₁ E₁ ∧
      (∑' i, Real.exp (-β*E₀ i)) = C * volumeZ Γ β 1 0 (K c₀) g ∧
      (∑' j, Real.exp (-β*E₁ j)) = C * volumeZ Γ β 1 0 (K c₁) g ∧
      HasSum (mixedWeight β s b₀ b₁ E₀ E₁) (C * volumeZ Γ β 1 0 M g) := by
  obtain ⟨b₀,b₁,E₀,E₁,_,_,A⟩ := anchored_spectra hn hg hb h g a w ha hw ε
  exact ⟨shift hb a w b ε,b₀,b₁,E₀,E₁,anchored_profile hb a w ha hw b ε,A⟩

end SK.Slab19
end

/- SKRetained19 -/

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
set_option maxHeartbeats 1400000
variable {Γ β r : ℝ} {K Y : Kern} {n : ℕ}

/-- An open test in the strong retained topology. -/
def far (Y : Kern) (j : ℕ) (r : ℝ) : Set CloneRetained :=
  {x | r < ‖x.1 (j,j)-Y‖}

theorem far_open (Y : Kern) (j : ℕ) (r : ℝ) : IsOpen (far Y j r) :=
  isOpen_lt continuous_const ((((continuous_apply (j,j)).comp continuous_fst).sub
    continuous_const).norm)

/-- Exact fixed-sample marginal before averaging in disorder. In particular
the tilt is the uncorrected physical K, and the sample is unchanged. -/
theorem diagonal_event (hg : 0≤Γ) (hb : 0<β) (K Y : Kern) (i : Fin n) (j : ℕ) (r : ℝ) :
    (cloneRetainedLaw hg hb 0 K i).toMeasure (far Y j r) =
      ∫⁻ g : Sample n, tiltedPathLaw Γ β K g {p | r < ‖Qblock β p-Y‖} ∂disorder n := by
  let κ := cloneOriginalInfiniteKernel (n:=n) hg hb 0 K
  change ((κ ∘ₘ disorder n).map (cloneRetainedActual β i)) (far Y j r) = _
  have op := (far_open Y j r).measurableSet
  rw [Measure.map_apply (clone_retained_actual_meas β i) op,
    Measure.bind_apply ((clone_retained_actual_meas β i) op) κ.measurable.aemeasurable]
  refine lintegral_congr (fun g => ?_)
  have hP : ∀ _ : ℕ, IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) :=
    fun _ => clone_panel_marked_probability hg hb 0 K g
  have h := @Measure.infinitePi_map_eval ℕ (fun _ => History n) _ (fun _ => clonePanelMarked Γ β 0 K g) hP j
  let S := {p : History n | r < ‖Qblock β p-Y‖}
  have hs : MeasurableSet S := by
    have e : Measurable (fun p : History n => Qblock β p) :=
      (clone_panel_full_meas (n:=n) β () ()).comp (Measurable.of_eval fun _ => measurable_id)
    exact measurableSet_lt measurable_const (e.sub measurable_const).norm
  change cloneOriginalInfinite Γ β 0 K g ((fun p => p j) ⁻¹' S) = clonePanelMarked Γ β 0 K g S
  rw [←Measure.map_apply (measurable_pi_apply j) hs]
  exact congrArg (fun μ : Measure (History n) => μ S) h

/-- The disorder exception need not be measurable. Use its measurable
hull, retaining exactly its outer mass. -/
theorem far_bound (hg : 0≤Γ) (hb : 0<β) (i : Fin n) (j : ℕ)
    {c : ℝ} {B : Set (Sample n)}
    (h : ∀ g∉B,(tiltedPathLaw Γ β K g).real {p | r ≤ ‖Qblock β p-Y‖} ≤ c) :
    (cloneRetainedLaw hg hb 0 K i).toMeasure (far Y j r) ≤
      disorder n B + ENNReal.ofReal c := by
  rw [diagonal_event]
  let A := toMeasurable (disorder n) B
  have hm : MeasurableSet A := measurableSet_toMeasurable _ _
  refine (lintegral_mono (g:=fun g => A.indicator (1 : Sample n → ℝ≥0∞) g +
    ENNReal.ofReal c) ?_).trans_eq ?_
  · intro g
    dsimp only
    have := tilted_prob hg hb K g
    by_cases e : g ∈ A
    · rw [indicator_of_mem e,Pi.one_apply]
      exact (prob_le_one).trans (le_add_right le_rfl)
    · apply le_add_left
      have d := h g (fun x => e (subset_toMeasurable _ _ x))
      have z := ENNReal.ofReal_le_ofReal d
      rw [ofReal_measureReal] at z
      refine le_trans (measure_mono ?_) z
      intro p hp
      exact (show r < ‖Qblock β p-Y‖ from hp).le
  · rw [lintegral_add_left (measurable_one.indicator hm),lintegral_indicator_one hm,
      lintegral_const,measure_univ,mul_one,measure_toMeasurable]

def diagonalTube (Γ β : ℝ) (K Y : Kern) : Prop :=
  ∀ r>0,∃ (δ C:ℝ) (B:∀ n,Set (Sample n)),0<δ ∧ 0<C ∧ SmallEvent disorder B ∧
    ∀ᶠ n in atTop,∀ g∉B n,(tiltedPathLaw Γ β K g).real
      {p | r≤‖Qblock β p-Y‖} ≤ C*Real.exp (-(n*δ))

variable {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}

theorem far_zero (hg : 0≤Γ) (hb : 0<β) (D : diagonalTube Γ β K Y)
    (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (j : ℕ) (hr : 0<r) : ρ.toMeasure (far Y j r) = 0 := by
  obtain ⟨δ,C,B,d,_,s,h⟩ := D r hr
  have t : Tendsto (fun n=>disorder n (B n) + ENNReal.ofReal (C*Real.exp (-(n*δ))))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,add_zero] using (show Tendsto _ _ _ from
      (show Tendsto (fun n=>disorder n (B n)) atTop (𝓝 0) from s).add
        (ENNReal.tendsto_ofReal (volume_exp_zero d C)))
  have ht : Tendsto (fun k => (cloneRetainedLaw hg hb 0 K (i k)).toMeasure (far Y j r))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (t.comp hN) (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hN.eventually h] with k hk
    exact far_bound hg hb (i k) j hk
  exact le_bot_iff.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ
    (far_open Y j r)).trans_eq ht.liminf_eq)

/-- All diagonal coordinates are the very same optimizer, simultaneously
under the original retained law, with no choice of a new subsequence. -/
theorem retained_diagonal (hg : 0≤Γ) (hb : 0<β) (D : diagonalTube Γ β K Y)
    (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂ρ.toMeasure,∀ j,x.1 (j,j) = Y := by
  apply ae_all_iff.mpr
  intro j
  have w (a : ℕ) : ∀ᵐ x ∂ρ.toMeasure, ¬ (1 / ((a:ℝ)+1) < ‖x.1 (j,j)-Y‖) := by
    simpa only [ae_iff,not_not,far] using far_zero hg hb D hN i hρ j
      (show 0 < 1 / ((a:ℝ)+1) by positivity)
  filter_upwards [ae_all_iff.mpr w] with x hx
  by_contra ne
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  exact hx k hk

end SK.Slab19
end

/- SKEvenClock19 -/

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
set_option maxHeartbeats 1200000
variable {Γ β : ℝ} {K Y : Kern}

def lag (β : ℝ) (F : C(R102UnitCircle,ℝ)) (t : ℝ) := F ((t/β : ℝ) : R102UnitCircle)

theorem lag_properties (hb : 0<β) {F : C(R102UnitCircle,ℝ)} (even : ∀ v,F (-v)=F v)
    (hF : (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y) :
    Continuous (lag β F) ∧ Function.Periodic (lag β F) β ∧ Function.Even (lag β F) ∧
    r102CircleDyad β (lag β F) =ᵐ[clock2] Y := by
  refine ⟨F.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp
    (continuous_id.div_const β)),?_,?_,?_⟩
  · intro x
    rw [lag,lag,add_div,div_self hb.ne',AddCircle.coe_add,AddCircle.coe_period,add_zero]
  · intro x
    rw [lag,lag,neg_div,AddCircle.coe_neg,even]
  · filter_upwards [hF] with x hx
    change F ((x.2:R102UnitCircle)-(x.1:R102UnitCircle))=Y x at hx
    rw [r102CircleDyad,lag,mul_div_cancel_left₀ _ hb.ne',AddCircle.coe_sub,←neg_sub (x.2:R102UnitCircle)
      (x.1:R102UnitCircle),even,hx]

/-- The signed comparison at the midpoint works on the full real
frequency line, including a possible zero atom. -/
theorem midpoint_thermal (β t x : ℝ) : thermal β (β/2) x ≤ thermal β t x := by
  unfold thermal
  apply div_le_div_of_nonneg_right _ (by positivity)
  have a : Real.exp (-t*x/2)*Real.exp (-t*x/2)=Real.exp (-t*x) := by
    rw [←Real.exp_add];congr 1;ring
  have b : Real.exp (-(β-t)*x/2)*Real.exp (-(β-t)*x/2)=Real.exp (-(β-t)*x) := by
    rw [←Real.exp_add];congr 1;ring
  have c : Real.exp (-t*x/2)*Real.exp (-(β-t)*x/2)=Real.exp (-(β/2)*x) := by
    rw [←Real.exp_add];congr 1;ring
  rw [show β-β/2=β/2 by ring]
  nlinarith [sq_nonneg (Real.exp (-t*x/2)-Real.exp (-(β-t)*x/2))]

theorem midpoint_folded (hb : 0<β) {H : ℝ→ℝ} {ν : Measure ℝ}
    (f : FoldedLaw β H ν) {t : ℝ} (ht : t ∈ Icc 0 β) : H (β/2) ≤ H t := by
  have h := f.prob
  have m : β/2 ∈ Icc (0:ℝ) β := ⟨by positivity,by linarith⟩
  rw [f.value _ m,f.value _ ht]
  let μ : ProbabilityMeasure ℝ := ⟨ν,h⟩
  exact integral_mono (thermal_integrable (ν:=μ) hb m f.support)
    (thermal_integrable (ν:=μ) hb ht f.support) (midpoint_thermal β t)

theorem lag_from_same_grid (hg : 0≤Γ) (hb : 0<β)
    {F : C(R102UnitCircle,ℝ)} {w : GridSpace β}
    (hF : (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y)
    (hw : unitProfile Γ hb w =ᵐ[clock2] Y) :
    EqOn (lag β F) (profile Γ hb w) (Icc 0 β) := by
  have c : Continuous (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle))) :=
    F.continuous.comp (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd).sub
      ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst))
  intro t ht
  have u : (0,t/β) ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 :=
    ⟨⟨le_rfl,zero_le_one⟩,div_nonneg ht.1 hb.le,(div_le_one hb).mpr ht.2⟩
  simpa only [lag,AddCircle.coe_zero,sub_zero,unitProfile,limitQ,mul_zero,
    mul_div_cancel₀ _ hb.ne',zero_sub,abs_neg,abs_of_nonneg ht.1] using
    square_ext c (unit_cont hg hb w) (hF.trans hw.symm) u

end SK.Slab19
end

/- SKSelected19 -/

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
set_option maxHeartbeats 1600000

variable {Γ β α : ℝ} {K Y : Kern}

theorem actual_witness (hg : 0≤Γ) (hb : 0<β) (D : diagonalTube Γ β K Y)
    {r : ℝ} (hr : 0<r) : ∃ (n : ℕ) (p : History n), ‖Qblock β p-Y‖ < r := by
  obtain ⟨δ,C,B,d,_,s,h⟩ := D r hr
  obtain ⟨n,hn,t,l⟩ := (h.and (((show Tendsto (fun n=>disorder n (B n)) atTop (𝓝 0)
    from s).eventually (gt_mem_nhds zero_lt_one)).and
    ((volume_exp_zero d C).eventually (gt_mem_nhds zero_lt_one)))).exists
  have ex : ∃ g,g∉B n := by
    by_contra! a
    rw [eq_univ_of_forall a,measure_univ] at t
    exact lt_irrefl _ t
  obtain ⟨g,e⟩ := ex
  have := tilted_prob hg hb K g
  have c := (hn g e).trans_lt l
  by_contra! a
  rw [show {p : History n | r ≤ ‖Qblock β p-Y‖}=univ from eq_univ_of_forall (a n),
    probReal_univ] at c
  exact lt_irrefl _ c

theorem optimizer_ae_unit (hg : 0≤Γ) (hb : 0<β) (D : diagonalTube Γ β K Y) :
    ∀ᵐ v ∂clock2, |Y v| ≤ 1 := by
  choose N p c using fun k : ℕ => actual_witness hg hb D
    (show 0 < 1/((k:ℝ)+1) by positivity)
  have h : Tendsto (fun k => Qblock β (p k)) atTop (𝓝 Y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) (fun k => (c k).le)
  obtain ⟨φ,_,l⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [l,ae_all_iff.mpr (fun k => (cross_mem β (p (φ k)) (p (φ k))).coeFn_toLp)]
    with v hv he
  apply le_of_tendsto hv.abs
  exact Eventually.of_forall fun k =>
    (congrArg abs (he k)).le.trans (cross_cap β _ _ v)

theorem lag_global_bound (hg : 0≤Γ) (hb : 0<β) (D : diagonalTube Γ β K Y)
    {F : C(R102UnitCircle,ℝ)}
    (hF : (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y) :
    ∀ t, |lag β F t| ≤ 1 := by
  let g := fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle))
  have c : Continuous g := F.continuous.comp
    (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd).sub
      ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst))
  have e : (fun v=>min |g v| 1) =ᵐ[clock2] (fun v => |g v|) := by
    filter_upwards [optimizer_ae_unit hg hb D,hF] with v hv e
    exact min_eq_left ((congrArg abs e).le.trans hv)
  intro t
  have h : (0,Int.fract (t/β)) ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 :=
    ⟨⟨le_rfl,zero_le_one⟩,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have eq := square_ext (c.abs.min continuous_const) c.abs e h
  simpa only [g,AddCircle.coe_zero,sub_zero,AddCircle.coe_fract,lag] using
    (min_eq_left_iff.mp eq)

theorem dense_harmonics {hb : 0<β} (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α) :
    PositiveHarmonics hb α f.L :=
  ⟨f.norm_lt,f.freq,f.strength,fun i=>⟨f.freq_pos i,f.str_pos i⟩,
   f.sum_str,f.total_lt,f.mode_sum⟩

end SK.Slab19
end

/- SKOff19 -/

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
set_option maxHeartbeats 1500000
variable {Γ β ε : ℝ} {K Y : Kern} {n : ℕ}
variable {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}

def moving (hb : 0<β) (j l : ℕ) (ε : ℝ) : Set CloneRetained :=
  {x | ε^2 < ‖x.1 (j,l)-cloneStaticProjection hb (x.1 (j,l))‖^2}

theorem moving_open (hb : 0<β) (j l : ℕ) (ε : ℝ) : IsOpen (moving hb j l ε) := by
  have h : Continuous (fun x : CloneRetained=>x.1 (j,l)) := (continuous_apply _).comp continuous_fst
  exact isOpen_lt continuous_const ((h.sub ((clone_static_projection_cont hb).comp h)).norm.pow 2)

/-- Exact conditional pair marginal under the same K. -/
theorem moving_event (hg : 0≤Γ) (hb : 0<β) (K : Kern) (i : Fin n)
    {j l : ℕ} (e : j≠l) (ε : ℝ) :
    (cloneRetainedLaw hg hb 0 K i).toMeasure (moving hb j l ε) =
      ∫⁻ g : Sample n, ((tiltedPathLaw Γ β K g).prod
        (tiltedPathLaw Γ β K g)) (nonstaticEvent β ε n) ∂disorder n := by
  let κ := cloneOriginalInfiniteKernel (n:=n) hg hb 0 K
  change ((κ ∘ₘ disorder n).map (cloneRetainedActual β i)) (moving hb j l ε) = _
  have op := (moving_open hb j l ε).measurableSet
  rw [Measure.map_apply (clone_retained_actual_meas β i) op,
    Measure.bind_apply ((clone_retained_actual_meas β i) op) κ.measurable.aemeasurable]
  refine lintegral_congr (fun g => ?_)
  have hP : ∀ _ : ℕ, IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) :=
    fun _ => clone_panel_marked_probability hg hb 0 K g
  have h := @Measure.infinitePi_map_eval_prod ℕ (fun _=>History n) _
    (fun _=>clonePanelMarked Γ β 0 K g) hP j l e
  have a : cloneRetainedActual β i ⁻¹' moving hb j l ε =
      (fun p : ℕ→History n => (p j,p l)) ⁻¹' nonstaticEvent β ε n := by
    ext p
    change (ε^2 < ‖Rblock β (p j) (p l)-cloneStaticProjection hb (Rblock β (p j) (p l))‖^2) ↔
      ε^2 < nonstaticSq β (p j,p l)
    rw [clone_nonstatic_norm_actual]
  rw [a,←Measure.map_apply ((measurable_pi_apply j).prodMk (measurable_pi_apply l))
    (nonstatic_event_meas β ε n)]
  exact congrArg (fun μ : Measure (Replicas n) => μ (nonstaticEvent β ε n)) h

theorem moving_zero (hg : 0≤Γ) (hb : 0<β) (S : RayPhysicalStatic Γ β K)
    (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    {j l : ℕ} (e : j≠l) (he : 0<ε) : ρ.toMeasure (moving hb j l ε)=0 := by
  obtain ⟨a,p,h⟩ := S ε he
  have t : Tendsto (fun n : ℕ=>ENNReal.ofReal (Real.exp (-(a*n)))) atTop (𝓝 0) := by
    simpa only [one_mul,ENNReal.ofReal_zero,mul_comm a] using
      ENNReal.tendsto_ofReal (volume_exp_zero p 1)
  have ht : Tendsto (fun k => (cloneRetainedLaw hg hb 0 K (i k)).toMeasure (moving hb j l ε))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (t.comp hN) (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hN.eventually h] with k hk
    rw [moving_event hg hb K _ e]
    refine (lintegral_mono (g:=fun _ => ENNReal.ofReal (Real.exp (-(a*N k)))) ?_).trans_eq ?_
    · intro g
      have := tilted_prob hg hb K g
      have z := ENNReal.ofReal_le_ofReal (hk g)
      rw [ofReal_measureReal] at z
      exact z
    · rw [lintegral_const,measure_univ,mul_one]
      rfl
  exact le_bot_iff.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ
    (moving_open hb j l ε)).trans_eq ht.liminf_eq)

theorem common_static (hg : 0≤Γ) (hb : 0<β) (S : RayPhysicalStatic Γ β K)
    (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂ρ.toMeasure,∀ j l, j≠l → x.1 (j,l) = cloneStaticProjection hb (x.1 (j,l)) := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro l
  by_cases e : j=l
  · exact ae_of_all _ fun _ h => (h e).elim
  have w (a : ℕ) : ∀ᵐ x ∂ρ.toMeasure, x ∉ moving hb j l (1/((a:ℝ)+1)) := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using moving_zero hg hb S hN i hρ e
      (show 0 < 1 / ((a:ℝ)+1) by positivity)
  filter_upwards [ae_all_iff.mpr w] with x hx _
  by_contra ne
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  exact hx k (pow_lt_pow_left₀ hk (by positivity) (by decide : (2:ℕ) ≠ 0))

end SK.Slab19
end

/- SKCommon19 -/

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
set_option maxHeartbeats 1700000
variable {Γ β : ℝ} {K Y : Kern}
variable {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}

/-- Strong retained limits with the true uncorrected tilted law and the
same physical diagonal. No choice of center is made after extraction. -/
theorem selected_clock (hg : 0≤Γ) (hb : 0<β)
    (D : diagonalTube Γ β K Y) {F : C(R102UnitCircle,ℝ)} (even : ∀ v,F (-v)=F v)
    (hF : (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y)
    (S : RayPhysicalStatic Γ β K) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (fun _=>lag β F) := by
  obtain ⟨c,p,e,q⟩ := lag_properties hb even hF
  have v := lag_global_bound hg hb D hF
  filter_upwards [retained_diagonal hg hb D hN i hρ, common_static hg hb S hN i hρ]
    with x diag off
  refine ⟨fun j => ?_,fun _=>c,fun _ t _=>v t,fun _ t _=>?_,off⟩
  · rw [diag]
    filter_upwards [q] with u hu
    rw [←mul_sub]
    change lag β F (β*(u.1-u.2)) = _ at hu
    rcases le_total 0 (β*(u.1-u.2)) with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,e _]
  · rw [sub_eq_neg_add,p (-t),e t]

/-- The choice of Y and its physical signed clock precedes the retained
subsequence. Corrected tests are at the tangent mark, while the full array
and the exponential concentration refer to K itself. -/
theorem signed_selection (hg : 0≤Γ) (hb : 0<β)
    (phase : R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb K) :
    ∃ Y∈optimizerSet β (physicalF Γ β) K,∃ F : C(R102UnitCircle,ℝ),
      (∀ Z∈optimizerSet β (physicalF Γ β) K,Z=Y) ∧
      (∀ w,HasDerivAt (fun t:ℝ=>envelope β (physicalF Γ β) (K+t • probeMark hb w))
        (oscProbe β Y w) 0) ∧
      (∀ v,F (-v)=F v) ∧
      ((fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y) ∧
      Continuous (lag β F) ∧ Function.Periodic (lag β F) β ∧ Function.Even (lag β F) ∧
      (∀ t,|lag β F t|≤1) ∧ (r102CircleDyad β (lag β F)=ᵐ[clock2] Y) ∧
      diagonalTube Γ β K Y ∧
      (∀ tests:ℕ→Kern,Tendsto (fun n i=>r102AnnealedPhaseMeanTest n Γ β (-(β^2/4))
        (shiftedMark (β^2/4) K Y) (tests i)) atTop (𝓝 (fun i=>inner ℝ (tests i) Y))) ∧
      ∀ (N : ℕ→ℕ), Tendsto N atTop atTop → ∀ (i : ∀ k,Fin (N k)) (ρ : ProbabilityMeasure CloneRetained),
        Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ) →
          (∀ᵐ x ∂ρ.toMeasure,∀ j,x.1 (j,j)=Y) ∧
          (RayPhysicalStatic Γ β K → ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (fun _=>lag β F)) := by
  obtain ⟨Y,hY,uniq,d,⟨F,e,f⟩,D,t⟩ := phase
  obtain ⟨a,b,c,h⟩ := lag_properties hb e f
  refine ⟨Y,hY,F,uniq,d,e,f,a,b,c,lag_global_bound hg hb D f,h,D,t,?_⟩
  exact fun _ n i _ μ => ⟨retained_diagonal hg hb D n i μ,fun S =>
    selected_clock hg hb D e f S n i μ⟩

/-- Convert one sampled midpoint and a folded law of the same diagonal
to a bound on the full periodic real clock. -/
theorem global_priced_clock (hg : 0≤Γ) (hb : 0<β) {F : C(R102UnitCircle,ℝ)}
    (even : ∀ v,F (-v)=F v)
    (hF : (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y)
    (bound : ∀ t,|lag β F t|≤1) {w : GridSpace β} {ν : Measure ℝ}
    (hw : unitProfile Γ hb w =ᵐ[clock2] Y) (fold : FoldedLaw β (profile Γ hb w) ν)
    {z : ↥Band} (hz : 0 ≤ z.val) (mid : z.val ≤ lag β F (β/2)) :
    RayClock β (lag β F) Y 1 ∧ ∀ t,z.val ≤ lag β F t := by
  obtain ⟨c,p,e,q⟩ := lag_properties hb even hF
  have b := lag_from_same_grid hg hb hF hw
  have d (t : ℝ) : z.val ≤ lag β F t := by
    let v := β*Int.fract (t/β)
    have hv : v∈Icc (0:ℝ) β := ⟨mul_nonneg hb.le (Int.fract_nonneg _),
      mul_le_of_le_one_right hb.le (Int.fract_lt_one _).le⟩
    have E : lag β F t=lag β F v := by
      rw [lag,lag,show v/β = Int.fract (t/β) from mul_div_cancel_left₀ _ hb.ne',
        AddCircle.coe_fract]
    rw [E,b hv]
    exact mid.trans ((b (show β/2∈Icc 0 β from ⟨by positivity,by linarith⟩)).le.trans
      (midpoint_folded hb fold hv))
  exact ⟨⟨c.measurable,p,e,fun t=>⟨hz.trans (d t),(le_abs_self _).trans (bound t)⟩,q⟩,d⟩

end SK.Slab19
end

/- SKCap19 -/

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
set_option maxHeartbeats 1800000
variable {Γ β : ℝ} {K Y : Kern}
variable {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained}

/-- One retained law is used for both witnesses. Their grid points need
not be identical, because their continuous lag functions coincide. -/
theorem same_law_center (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (D : diagonalTube Γ β K Y) {F : C(R102UnitCircle,ℝ)} (even : ∀ v,F (-v)=F v)
    (hF : (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y)
    (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (j : ℕ) (cap : R102PrimalMarkedPriceCap (Γ:=Γ) hb K ρ j)
    (fold : ∀ᵐ x ∂ρ.toMeasure, ∃ (w : GridSpace β) (ν : Measure ℝ),
      unitProfile Γ hb w =ᵐ[clock2] x.1 (j,j) ∧ FoldedLaw β (profile Γ hb w) ν) :
    RayMarkedCenter Γ hb K Y := by
  obtain ⟨x,⟨w,α,z,_,u,_,p,e,m⟩,⟨v,ν,hv,f⟩,d⟩ :=
    (cap.and (fold.and (retained_diagonal hg hb D hN i hρ))).exists
  rw [d j] at u p e hv
  have mid : z.val ≤ lag β F (β/2) := m.trans_eq
    (lag_from_same_grid hg hb hF u (show β/2 ∈ Icc 0 β from ⟨by positivity,by linarith⟩)).symm
  obtain ⟨a,b⟩ := global_priced_clock hg hb even hF (lag_global_bound hg hb D hF)
    hv f (p.2.1 z p.1).1 mid
  exact ⟨lag β F,α,z,a,p.1,p.2.1,e,b⟩

/-- Fixed original K. A folded diagonal and the conditional thermal
words are needed only at one coordinate of this particular retained law. -/
theorem center_of_thermal (hg : 0<Γ) (hb : 0<β) (K : Kern)
    (phase : R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb K)
    (hK : positiveClock K) (hRP : R102MarkedFiniteHalfReflection Γ β 0 K)
    (S : RayPhysicalStatic Γ β K)
    (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 K (i k)) atTop (𝓝 ρ))
    (j : ℕ)
    (grid : ∀ᵐ x ∂ρ.toMeasure, ∃ (w : GridSpace β) (ν : Measure ℝ),
      GridGood Γ hb w ∧ unitProfile Γ hb w =ᵐ[clock2] x.1 (j,j) ∧
      FoldedLaw β (profile Γ hb w) ν)
    (thermal : R102PrimalMarkedThermalWords (Γ:=Γ) hb K ρ j) :
    ∃ Y∈optimizerSet β (physicalF Γ β) K, RayMarkedCenter Γ hb K Y := by
  obtain ⟨Y,hY,_,_,⟨F,e,f⟩,D,_⟩ := phase
  have hC := selected_clock hg.le hb D e f S hN i hρ
  apply Exists.intro Y
  refine ⟨hY,same_law_center hg.le hb K D e f hN i hρ j ?_ ?_⟩
  · apply clone_primal_marked_sampled_price_cap_of_thermal hg hb hK hRP N hN i hρ
      (fun _ _ => lag β F) hC S j _ thermal
    filter_upwards [grid,retained_diagonal hg.le hb D hN i hρ] with x hx dx
    obtain ⟨w,_,hw,h,_⟩ := hx
    refine ⟨w,hw,h,?_⟩
    rw [dx j] at h
    intro t ht
    rw [←lag_from_same_grid hg.le hb f h ht]
    exact lag_global_bound hg.le hb D f t
  · filter_upwards [grid] with x hx
    obtain ⟨w,ν,_,hw,l⟩ := hx
    exact ⟨w,ν,hw,l⟩

end SK.Slab19
end
