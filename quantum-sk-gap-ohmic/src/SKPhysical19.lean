module

public import SKPhase19
public import SKR102Pass18SelectionJoin
public import SKCloneSummableOscillatorReflection

@[expose] public section


/- SKGeneric19 -/

noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact Next17
set_option maxHeartbeats 1400000
variable {Γ β u w α : ℝ} {K Y : Kern}

theorem actual_anchored : R102OriginalAnchoredSpectralTraceInput := by
  intro n m hn Γ β hg hb g a w ha hw b ε l h
  obtain ⟨v₀,v₁,e₀,e₁,_,_,p⟩ := anchored_spectra hn hg.le hb ⟨l,h⟩ g a w ha hw ε
  exact ⟨v₀,v₁,e₀,e₁,p⟩

/-- Three actual traces at the original sample, including the common
occupation-basis trace used by the pressure comparison. -/
theorem partition_identity {n m : ℕ} (hn : 0<n)
    {b : ℝ} (hg : 0<Γ) (hb : 0<β) (h : b∈Ioo (0:ℝ) 1)
    (g : Sample n) (a w : Fin (m+1)→ℝ) (ha : ∀ j,0<a j) (hw : ∀ j,0<w j)
    (ε : ℝ) :
    ∃ s : R102OriginalSlabFrames n (Mode n m) β b,
      R102OriginalFiniteSlabPartitionIdentity (Γ:=Γ) hb ⟨h.1.le,h.2.le⟩
        (∑ j : Fin m,a j.succ • probeMark hb (w j.succ)) (a 0) (w 0) ε g s :=
  r102_anchored_finite_partition_identity actual_anchored hn hg hb h g a w ha hw ε

/-- The finite base can be any finite positive oscillator family.
The dense auxiliary frequencies and complementary baths are preserved. -/
theorem finite_base_phase (hg : 0<Γ) (hb : 0<β) (hα : 0<α)
    {I : Type*} [Fintype I] (A W : I→ℝ) (ha : ∀ i,0<A i) (hw : ∀ i,0<W i) :
    let K : Kern := ∑ i,A i • probeMark hb (W i)
    ∃ f : R102DensePresentGenericFamily (Γ:=Γ) hb K α,
      R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb (K+f.L) := by
  intro T
  obtain ⟨f,t⟩ := r102_original_fixed_generic_selection_of_finite_partition_identity
    hg.le hb T hα (fun _=>Unit)
  exact ⟨f,t (r102_anchored_generic_partition_input actual_anchored hg hb f A W ha hw rfl)⟩

/-- R102 Ch6:151,183. Fixed positive mark before the thermodynamic
limit and auxiliary removal. The full operator gate is discharged. -/
theorem actual_positive_phase (hg : 0<Γ) (hb : 0<β)
    (hu : 0<u) (hw : 0<w) (hα : 0<α) :
    ∃ L,PositiveHarmonics hb α L ∧
      R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb (u • probeMark hb w+L) :=
  r102_anchored_fixed_positive_mark_phase actual_anchored hg hb hu hw hα

end SK.Slab19
end

/- SKGram19 -/
noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
set_option maxHeartbeats 1400000
variable {β w x y : ℝ}

def liftAt (β w x : ℝ) := Real.exp (2*(β*x)*w)

def weightAt (β w x r : ℝ) :=
  Real.exp (-(β*x)*w) * (if r ≤ liftAt β w x then 1 else Real.exp (-β*w))

def spectralInterval (β w : ℝ) := volume.restrict (Ioc (1:ℝ) (liftAt β w 1))

instance (β w : ℝ) : IsFiniteMeasure (spectralInterval β w) := by
  unfold spectralInterval
  infer_instance

theorem lift_mono (hb : 0<β) (hw : 0<w) : Monotone (liftAt β w) := by
  intro x y h
  exact Real.exp_le_exp.mpr (by gcongr)

theorem weight_meas (β w : ℝ) :
    Measurable (fun z : ℝ × ℝ => weightAt β w z.1 z.2) := by
  unfold weightAt liftAt
  apply Measurable.mul (by fun_prop)
  exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop))
    measurable_const measurable_const

theorem weight_unit (hb : 0<β) (hw : 0<w) (hx : 0≤x) (r : ℝ) :
    ‖weightAt β w x r‖ ≤ 1 := by
  unfold weightAt
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_one₀ (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_nonneg hb.le hx) hw.le]))
    (abs_nonneg _)
  split
  · simp
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)

theorem step_mass (hb : 0<β) (hw : 0<w) (hx : x∈Icc (0:ℝ) 1) (c : ℝ) :
    (∫ r, (Iic (liftAt β w x)).indicator (fun _=>c) r ∂spectralInterval β w) =
      (liftAt β w x-1)*c := by
  have u : 1 ≤ liftAt β w x := by
    simpa [liftAt] using lift_mono hb hw hx.1
  have v := lift_mono hb hw hx.2
  rw [integral_indicator measurableSet_Iic,spectralInterval,Measure.restrict_restrict
      measurableSet_Iic,show Iic (liftAt β w x) ∩ Ioc 1 (liftAt β w 1) =
      Ioc 1 (liftAt β w x) by ext r;simp only [mem_inter_iff,mem_Iic,mem_Ioc];grind,
    setIntegral_const,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr u),
    smul_eq_mul]

theorem ordered_gram (hb : 0<β) (hw : 0<w) (hx : x∈Icc (0:ℝ) 1)
    (hy : y∈Icc (0:ℝ) 1) (h : x≤y) :
    (∫ r,weightAt β w x r * weightAt β w y r ∂spectralInterval β w) =
      (1-Real.exp (-β*w)^2)*oscillator β w (x,y) := by
  let q := Real.exp (-β*w)
  let B := fun z => Real.exp (-(β*z)*w)
  let T := fun z (c : ℝ) => (Iic (liftAt β w z)).indicator (fun _=>c)
  let μ := spectralInterval β w
  have eq (r : ℝ) : weightAt β w x r * weightAt β w y r =
      B x*B y*(q^2+T y (q-q^2) r+T x (1-q) r) := by
    have le := lift_mono hb hw h
    simp only [weightAt,T,indicator,mem_Iic,B,q]
    split_ifs <;> first | ring1 | grind
  have i (z c : ℝ) : Integrable (T z c) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have a : 1 ≤ liftAt β w 1 := by simpa [liftAt] using lift_mono hb hw zero_le_one
  have mass : μ.real univ = liftAt β w 1 - 1 := by
    rw [measureReal_def]
    simp only [μ,spectralInterval,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr a)]
  simp_rw [eq]
  erw [integral_const_mul,integral_add ((integrable_const (q^2)).add (i y (q-q^2))) (i x (1-q)),
    integral_add (integrable_const (q^2)) (i y (q-q^2)),integral_const,mass,smul_eq_mul,
    step_mass hb hw hy,step_mass hb hw hx]
  have c : liftAt β w 1*q^2=1 := by
    unfold q
    rw [liftAt,sq,←Real.exp_add,←Real.exp_add,show 2*(β*1)*w+(-β*w+-β*w)=0 by ring,Real.exp_zero]
  have d : B x * B y * liftAt β w x = Real.exp (-(β*y-β*x)*w) := by
    unfold B liftAt
    rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
  have e : B x * B y * liftAt β w y * q = Real.exp (-(β-(β*y-β*x))*w) := by
    unfold B liftAt q
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]; congr 1; ring
  have t : β*x ≤ β*y := by gcongr
  simp only [oscillator,thermal,abs_of_pos hw,abs_of_nonpos (sub_nonpos.mpr t),neg_sub]
  simp only [neg_sub] at d e
  rw [←d,←e]
  change _ = (1-q^2)*(_/(1+q))
  rw [←mul_div_assoc,eq_div_iff (show 1+q≠0 by unfold q;positivity)]
  linear_combination (B x * B y * (1+q))*c

theorem weight_gram (hb : 0<β) (hw : 0<w) (hx : x∈Icc (0:ℝ) 1)
    (hy : y∈Icc (0:ℝ) 1) :
    (∫ r,weightAt β w x r * weightAt β w y r ∂spectralInterval β w) =
      (1-Real.exp (-β*w)^2)*oscillator β w (x,y) := by
  rcases le_total x y with t|t
  · exact ordered_gram hb hw hx hy t
  simp_rw [mul_comm (weightAt β w x _)]
  rw [ordered_gram hb hw hy hx t]
  simp only [oscillator,abs_sub_comm (β*y)]

def wave (u : ClockVector) (β w r : ℝ) :=
  ∫ s,u s*weightAt β w s r ∂clock

theorem probe_gram (hb : 0<β) (hw : 0<w) (u v : ClockVector) :
    (1-Real.exp (-β*w)^2) * inner ℝ (clockRank u v) (probeMark hb w) =
      ∫ r,wave u β w r * wave v β w r ∂spectralInterval β w := by
  let μ := spectralInterval β w
  let A := fun z : (ℝ×ℝ)×ℝ => separableTest u v z.1 *
    (weightAt β w z.1.1 z.2 * weightAt β w z.1.2 z.2)
  have i : Integrable A (clock2.prod μ) := by
    have m : Measurable A := by
      have s : Measurable (separableTest u v) := ((Lp.stronglyMeasurable u).measurable.comp
        measurable_fst).mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
      exact (s.comp measurable_fst).mul
        (((weight_meas β w).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          ((weight_meas β w).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    refine (((separated_mem u v).integrable (by norm_num)).norm.comp_fst μ).mono'
      m.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_clock] with z hz
    change ‖separableTest u v z.1 * _‖ ≤ ‖separableTest u v z.1‖
    rw [norm_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (mul_le_one₀ (weight_unit hb hw hz.1.1 z.2) (norm_nonneg _) (weight_unit hb hw hz.2.1 z.2))
  rw [probe_pair,oscProbe,←integral_const_mul]
  calc
    _ = ∫ z,A z ∂clock2.prod μ := by
      rw [integral_prod A i]
      apply integral_congr_ae
      filter_upwards [ae_clock,(separated_mem u v).coeFn_toLp] with z hz e
      dsimp only [A,μ,clockRank]
      rw [integral_const_mul]
      rw [e,weight_gram hb hw hz.1 hz.2]
      ring
    _ = _ := by
      rw [integral_prod_symm A i]
      apply integral_congr_ae
      apply ae_of_all
      intro r
      dsimp only [wave]
      rw [←integral_prod_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      simp only [A,separableTest]
      ring

theorem probe_positive (hb : 0<β) (hw : 0<w) : positiveClock (probeMark hb w) := by
  have l := Real.exp_lt_one_iff.mpr (show -β*w<0 from mul_neg_of_neg_of_pos (by linarith) hw)
  have c : 0 < 1-Real.exp (-β*w)^2 := by nlinarith [Real.exp_pos (-β*w)]
  constructor
  · intro u v
    apply mul_left_cancel₀ c.ne'
    rw [probe_gram hb hw u v,probe_gram hb hw v u]
    exact integral_congr_ae (ae_of_all _ fun _=>mul_comm _ _)
  · intro u
    apply nonneg_of_mul_nonneg_right _ c
    rw [probe_gram hb hw u u]
    exact integral_nonneg fun _ => mul_self_nonneg _

theorem positive_add {U V : Kern} (a : positiveClock U) (b : positiveClock V) :
    positiveClock (U+V) := by
  constructor
  · intro u v
    rw [inner_add_right,inner_add_right,a.1 u v,b.1 u v]
  · intro u
    rw [inner_add_right]
    exact add_nonneg (a.2 u) (b.2 u)

theorem harmonic_positive (hb : 0<β) {ε : ℝ} {L : Kern} (p : PositiveHarmonics hb ε L) :
    positiveClock L := by
  obtain ⟨_,w,a,h,_,_,l⟩ := p
  have H (s : Finset ℕ) : positiveClock (∑ i∈s,a i • probeMark hb (w i)) := by
    induction s using Finset.induction_on with
    | empty => simp [positiveClock]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact positive_add (cone_smul (h i).2.le (probe_positive hb (h i).1)) ih
  have g (u v : ClockVector) :
      Tendsto (fun s : Finset ℕ => inner ℝ (clockRank u v)
        (∑ i∈s,a i • probeMark hb (w i))) atTop (𝓝 (inner ℝ (clockRank u v) L)) :=
    tendsto_const_nhds.inner l
  exact ⟨fun u v => tendsto_nhds_unique (g u v)
    ((g v u).congr (fun s => (H s).1 v u)),fun u =>
      ge_of_tendsto (g u u) (Eventually.of_forall fun s=>(H s).2 u)⟩

theorem marked_positive (hb : 0<β) (hw : 0<w) {u ε : ℝ} (h : 0<u)
    {L : Kern} (p : PositiveHarmonics hb ε L) : positiveClock (u • probeMark hb w+L) :=
  positive_add (cone_smul h.le (probe_positive hb hw)) (harmonic_positive hb p)

/-- One positive sequence for the original fixed mode and the generic
tail. In particular no base mode is absorbed into the tail budget. -/
theorem marked_series (hb : 0<β) (hw : 0<w) {u ε : ℝ} (h : 0<u)
    {L : Kern} (p : PositiveHarmonics hb ε L) :
    ∃ a f : ℕ→ℝ, a 0=u ∧ f 0=w ∧ (∀ i,0<a i) ∧ (∀ i,0<f i) ∧ Summable a ∧
      (∑' i,a i)<u+ε ∧ (∑' i,a i • probeMark hb (f i))=u • probeMark hb w+L := by
  obtain ⟨_,v,b,hb',s,c,hs⟩ := p
  let a : ℕ→ℝ := fun i => Nat.casesOn i u b
  let f : ℕ→ℝ := fun i => Nat.casesOn i w v
  have sa : Summable a := (summable_nat_add_iff 1).mp s
  have sb : Summable (fun i => a i • probeMark hb (f i)) :=
    (summable_nat_add_iff 1).mp hs.summable
  refine ⟨a,f,rfl,rfl,?_,?_,sa,?_,?_⟩
  · rintro (_|k)
    · exact h
    · exact (hb' k).2
  · rintro (_|k)
    · exact hw
    · exact (hb' k).1
  · rw [sa.tsum_eq_zero_add]
    exact add_lt_add_right c u
  · rw [sb.tsum_eq_zero_add]
    exact congrArg (fun T => u • probeMark hb w + T) hs.tsum_eq

end SK.Slab19
end

/- SKRay19 -/

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
set_option maxHeartbeats 1600000
variable {Γ β u w ε : ℝ} {K Y L : Kern}

/-- Combine the fixed positive oscillator and the auxiliary modes before
applying finite replica reflection, at the unchanged sample and volume. -/
theorem marked_reflection (hg : 0≤Γ) (hb : 0<β) (hw : 0<w) (hu : 0<u)
    (p : PositiveHarmonics hb ε L) :
    R102MarkedFiniteHalfReflection Γ β 0 (u • probeMark hb w + L) := by
  obtain ⟨a,f,_,_,h,k,s,_,e⟩ := marked_series hb hw hu p
  rw [←e]
  exact r102_clone_actual_summable_oscillator_finite_reflection hg hb a f h k s

/-- Common extraction at one fixed mark. The choice of site stays in the
actual sample throughout. -/
theorem marked_subsequence (hg : 0≤Γ) (hb : 0<β) (K : Kern) :
    ∃ (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) (ρ : ProbabilityMeasure CloneRetained),
      Tendsto N atTop atTop ∧
      Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ) := by
  obtain ⟨φ,ρ,a,b⟩ := clone_original_retained_extract hg hb Nat.succ
    (fun _=>0) (fun _=>K) (fun _=>0) (cloneMarkJumpCost Γ β 0 K) (fun _=>le_rfl)
  exact ⟨fun k=>φ k+1,fun _=>0,ρ,(strictMono_nat_of_lt_succ fun i=>
    Nat.succ_lt_succ (a (Nat.lt_succ_self i))).tendsto_atTop,b⟩

/-- Physical inputs to the centered comparison. Both probabilistic
assertions concern one coordinate of a single retained limit. -/
theorem positive_center (hg : 0<Γ) (hb : 0<β) (hw : 0<w) (hu : 0<u)
    (p : PositiveHarmonics hb ε L)
    (phase : R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb (u • probeMark hb w + L))
    (S : RayPhysicalStatic Γ β (u • probeMark hb w + L))
    (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) (ρ : ProbabilityMeasure CloneRetained)
    (hN : Tendsto N atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 (u • probeMark hb w+L) (i k)) atTop (𝓝 ρ))
    (j : ℕ)
    (grid : ∀ᵐ x ∂ρ.toMeasure, ∃ (g : GridSpace β) (ν : Measure ℝ),
      GridGood Γ hb g ∧ unitProfile Γ hb g =ᵐ[clock2] x.1 (j,j) ∧
      FoldedLaw β (profile Γ hb g) ν)
    (thermal : R102PrimalMarkedThermalWords (Γ:=Γ) hb (u • probeMark hb w+L) ρ j) :
    ∃ Y∈optimizerSet β (physicalF Γ β) (u • probeMark hb w+L),
      RayMarkedCenter Γ hb (u • probeMark hb w+L) Y :=
  center_of_thermal hg hb _ phase (marked_positive hb hw hu p)
    (marked_reflection hg.le hb hw hu p) S hN i hρ j grid thermal

end SK.Slab19
end

/- SKSupport19 -/

noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Micro WardSpectral
open scoped ENNReal Classical RealInnerProductSpace
namespace SK.Slab19
open SKPressureContact
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
variable {Γ β u w α : ℝ} {K Y L : Kern}

/-- At every fixed positive oscillator and every auxiliary budget, the
actual thermodynamic phase has one signed clock, joint tests at its own
corrected tangent, and that same center on *all* strong retained limits.
The replica reflection and the clock cone refer to the original mark. -/
theorem signed_positive (hg : 0<Γ) (hb : 0<β)
    (hu : 0<u) (hw : 0<w) (hα : 0<α) :
    ∃ L,PositiveHarmonics hb α L ∧
      let T := u • probeMark hb w + L
      positiveClock T ∧ R102MarkedFiniteHalfReflection Γ β 0 T ∧
      ∃ Y∈optimizerSet β (physicalF Γ β) T,∃ H : ℝ→ℝ,
        (∀ Z∈optimizerSet β (physicalF Γ β) T,Z=Y) ∧
        (∀ v,HasDerivAt (fun t:ℝ=>envelope β (physicalF Γ β) (T+t • probeMark hb v))
          (oscProbe β Y v) 0) ∧
        Continuous H ∧ Function.Periodic H β ∧ Function.Even H ∧
        (∀ t,|H t|≤1) ∧ (r102CircleDyad β H=ᵐ[clock2] Y) ∧
        diagonalTube Γ β T Y ∧
        (∀ tests:ℕ→Kern,Tendsto (fun n i=>r102AnnealedPhaseMeanTest n Γ β (-(β^2/4))
          (shiftedMark (β^2/4) T Y) (tests i)) atTop (𝓝 (fun i=>inner ℝ (tests i) Y))) ∧
        (∃ (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) (ρ : ProbabilityMeasure CloneRetained),
          Tendsto N atTop atTop ∧
          Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 T (i k)) atTop (𝓝 ρ)) ∧
        ∀ (N : ℕ→ℕ), Tendsto N atTop atTop → ∀ (i : ∀ k,Fin (N k)) (ρ : ProbabilityMeasure CloneRetained),
          Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 T (i k)) atTop (𝓝 ρ) →
          (∀ x∈ρ.toMeasure.support,∀ j,x.1 (j,j)=Y) ∧
          (∀ᵐ x ∂ρ.toMeasure,∀ j,x.1 (j,j)=Y) ∧
          (RayPhysicalStatic Γ β T → ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (fun _=>H)) := by
  obtain ⟨L,hL,p⟩ := actual_positive_phase hg hb hu hw hα
  let T := u • probeMark hb w + L
  obtain ⟨Y,hY,F,uniq,d,_,_,c,t,e,a,v,D,h,M⟩ := signed_selection hg.le hb p
  refine ⟨L,hL,marked_positive hb hw hu hL,marked_reflection hg.le hb hw hu hL,
    Y,hY,lag β F,uniq,d,c,t,e,a,v,D,h,marked_subsequence hg.le hb T,?_⟩
  intro N hN i ρ hρ
  refine ⟨?_,M N hN i ρ hρ⟩
  intro x hx j
  exact uniq _ (r102_original_retained_marked_support_optimizer hg.le hb T N hN i hρ hx j)

/-- Exact remaining same-mark joins, only on genuine generic phases.
The particular retained limit and coordinate used by the grid and
thermal constructions are shared. -/
def remaining (Γ : ℝ) (hg : 0<Γ) {β : ℝ} (hb : 0<β) : Prop :=
  ∀ w>0, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ α : ℝ in 𝓝[>] 0,
    ∀ L,PositiveHarmonics hb α L →
      let T := u • probeMark hb w+L
      R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb T →
      RayPhysicalStatic Γ β T ∧
        ∃ (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) (ρ : ProbabilityMeasure CloneRetained) (j : ℕ),
          Tendsto N atTop atTop ∧
          Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 T (i k)) atTop (𝓝 ρ) ∧
          (∀ᵐ x ∂ρ.toMeasure, ∃ (g : GridSpace β) (ν : Measure ℝ),
            GridGood Γ hb g ∧ unitProfile Γ hb g =ᵐ[clock2] x.1 (j,j) ∧
            FoldedLaw β (profile Γ hb g) ν) ∧
          R102PrimalMarkedThermalWords (Γ:=Γ) hb T ρ j

theorem attach_of_remaining (hg : 0<Γ) (hb : 0<β)
    (data : remaining Γ hg hb) : RayAttachment Γ hb := by
  intro w hw
  filter_upwards [data w hw,self_mem_nhdsWithin] with u h hu
  intro ε hε
  obtain ⟨α,hα,hsmall,k⟩ := ((show ∀ᶠ α : ℝ in 𝓝[>] 0, 0<α from self_mem_nhdsWithin).and
    (((show ∀ᶠ α : ℝ in 𝓝[>] 0, α < ε from
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε))).and h)).exists
  obtain ⟨L,p,g⟩ := actual_positive_phase hg hb (show 0<u from hu) hw hα
  obtain ⟨S,N,i,ρ,j,n,t,a,b⟩ := k L p g
  refine ⟨L,?_,positive_center hg hb hw (show 0<u from hu) p g S N i ρ n t j a b⟩
  obtain ⟨d,f,r,e,v,l,q⟩ := p
  exact ⟨d.trans hsmall,f,r,e,v,l.trans hsmall,q⟩

theorem secant_of_remaining (hg : 0<Γ) (hb : 0<β)
    {C : ℝ→ℝ} {D : Kern} (ref : RayClock β C D 1)
    (base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C)
    (χ1 : (∫ t in 0..β,C t) < 1)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (data : remaining Γ hg hb) : SecantUpper Γ hb D :=
  r102_original_printed_right_secant hg.le hb d
    (marked17_generic_input hg hb ref base χ1 (attach_of_remaining hg hb data))

end SK.Slab19
end
