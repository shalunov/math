import A21WeakConvergence
import A21WeakCarrier
import A21WeakCanonical
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
open Set Filter MeasureTheory
open scoped ENNReal Topology symmDiff
set_option linter.style.haveILetI false
noncomputable section
namespace A21Weak
theorem measurePreserving_of_ae_tendsto {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [PseudoMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [HasOuterApproxClosed Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Nat → X → Y} {g : X → Y} (hf : ∀ n, MeasurePreserving (f n) μ ν)
    (hg : Measurable g) (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    MeasurePreserving g μ ν := by
  refine ⟨hg, ?_⟩
  let := μ.isFiniteMeasure_map g
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map hg.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  have H (n : Nat) : (∫ x, φ (f n x) ∂μ) = ∫ y, φ y ∂ν := by
    rw [← integral_map (hf n).measurable.aemeasurable φ.continuous.measurable.aestronglyMeasurable,
      (hf n).map_eq]
  have hlim := tendsto_integral_of_dominated_convergence (bound := fun _ : X => ‖φ‖)
    (fun n => (φ.continuous.measurable.comp (hf n).measurable).aestronglyMeasurable)
    (integrable_const ‖φ‖)
    (fun n => Eventually.of_forall fun x => φ.norm_coe_le_norm (f n x))
    (ht.mono fun x hx => (φ.continuous.tendsto (g x)).comp hx)
  change Tendsto (fun n => ∫ x, φ (f n x) ∂μ) atTop (𝓝 (∫ x, φ (g x) ∂μ)) at hlim
  rw [show (fun n => ∫ x, φ (f n x) ∂μ) = (fun _ : Nat => ∫ y, φ y ∂ν) from funext H] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
#print axioms measurePreserving_of_ae_tendsto

theorem isClosed_prescribed_Lp_law {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν] :
    IsClosed {f : Lp ℝ 1 μ | MeasurePreserving (f : X → ℝ) μ ν} := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  obtain ⟨ns, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  exact measurePreserving_of_ae_tendsto (fun n => hf (ns n)) (Lp.stronglyMeasurable g).measurable hs
#print axioms isClosed_prescribed_Lp_law

theorem measure_symmDiff_closed_le_shell_add_bad {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {f g : X → X} (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    {K : Set X} (hK : IsClosed K) (r : ℝ) :
    μ ((f ⁻¹' K) ∆ (g ⁻¹' K)) ≤
      μ (Metric.cthickening r K \ K) + μ (Metric.cthickening r K \ K) +
      μ {x | r ≤ dist (f x) (g x)} := by
  let D := Metric.cthickening r K \ K
  let B := {x | r ≤ dist (f x) (g x)}
  have hD : MeasurableSet D := Metric.isClosed_cthickening.measurableSet.diff hK.measurableSet
  have H : ((f ⁻¹' K) ∆ (g ⁻¹' K)) ⊆ (g ⁻¹' D ∪ f ⁻¹' D) ∪ B := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Or.inr hb
    have hd : dist (f x) (g x) ≤ r := (lt_of_not_ge hb).le
    rw [Set.symmDiff_def] at hx
    rcases hx with ⟨ht, hf⟩ | ⟨ht, hf⟩
    · exact Or.inl (Or.inl ⟨Metric.mem_cthickening_of_dist_le (g x) (f x) r K ht
        (by rwa [dist_comm]), hf⟩)
    · exact Or.inl (Or.inr ⟨Metric.mem_cthickening_of_dist_le (f x) (g x) r K ht hd,hf⟩)
  refine (measure_mono H).trans ((measure_union_le _ _).trans ?_)
  have H' := measure_union_le (μ := μ) (g ⁻¹' D) (f ⁻¹' D)
  rw [hg.measure_preimage hD.nullMeasurableSet, hf.measure_preimage hD.nullMeasurableSet] at H'
  exact add_le_add H' le_rfl

theorem preimage_closed_of_inMeasure {X I : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {l : Filter I}
    {f : I → X → X} {g : X → X} (hf : ∀ i, MeasurePreserving (f i) μ μ)
    (hg : MeasurePreserving g μ μ) (ht : TendstoInMeasure μ f l g)
    {K : Set X} (hK : IsClosed K) :
    Tendsto (fun i => μ ((f i ⁻¹' K) ∆ (g ⁻¹' K))) l (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun b hb => (not_lt_of_ge bot_le hb).elim, ?_⟩
  intro b hb
  have hhalf : 0 < b/2 := ENNReal.half_pos hb.ne'
  have hs := (tendsto_shell (μ := μ) hK).add (tendsto_shell (μ := μ) hK)
  simp only [zero_add] at hs
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hs.eventually (gt_mem_nhds hhalf))
  have hball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (half_pos hδ).le]
    linarith
  have hbad := (tendstoInMeasure_iff_dist.mp ht (δ/2) (half_pos hδ)).eventually
    (gt_mem_nhds hhalf)
  filter_upwards [hbad] with i hi
  refine (measure_symmDiff_closed_le_shell_add_bad (hf i) hg hK (δ/2)).trans_lt ?_
  rw [← ENNReal.add_halves b]
  exact ENNReal.add_lt_add (hsub hball) hi
#print axioms preimage_closed_of_inMeasure
theorem preimage_of_inMeasure {X I : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [Measure.InnerRegularCompactLTTop μ] {l : Filter I}
    {f : I → X → X} {g : X → X}
    (hf : ∀ i, MeasurePreserving (f i) μ μ) (hg : MeasurePreserving g μ μ)
    (ht : TendstoInMeasure μ f l g)
    {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun i => μ ((f i ⁻¹' A) ∆ (g ⁻¹' A))) l (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun b hb => (not_lt_of_ge bot_le hb).elim, ?_⟩
  intro b hb
  have hhalf : 0 < b/2 := ENNReal.half_pos hb.ne'
  have hquarter : 0 < (b/2)/2 := ENNReal.half_pos hhalf.ne'
  obtain ⟨K,hKA,hK,hsmall⟩ := hA.exists_isCompact_sdiff_lt
    (measure_ne_top μ A) hquarter.ne'
  have hKb := hK.isClosed
  have he := (preimage_closed_of_inMeasure hf hg ht hKb).eventually (gt_mem_nhds hhalf)
  have hAK : A ∆ K = A \ K := by
    rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr hKA, union_empty]
  have hKA' : K ∆ A = A \ K := by rw [symmDiff_comm, hAK]
  have hmeas : MeasurableSet (A \ K) := hA.diff hKb.measurableSet
  filter_upwards [he] with i hi
  have hferr : μ ((f i ⁻¹' A) ∆ (f i ⁻¹' K)) = μ (A \ K) := by
    change μ (f i ⁻¹' (A ∆ K)) = _
    rw [hAK, (hf i).measure_preimage hmeas.nullMeasurableSet]
  have hgerr : μ ((g ⁻¹' K) ∆ (g ⁻¹' A)) = μ (A \ K) := by
    change μ (g ⁻¹' (K ∆ A)) = _
    rw [hKA', hg.measure_preimage hmeas.nullMeasurableSet]
  calc
    _ ≤ μ ((f i ⁻¹' A) ∆ (f i ⁻¹' K)) + μ ((f i ⁻¹' K) ∆ (g ⁻¹' K)) +
          μ ((g ⁻¹' K) ∆ (g ⁻¹' A)) := by
            apply (measure_symmDiff_le (f i ⁻¹' A) (g ⁻¹' K) (g ⁻¹' A)).trans
            exact add_le_add (measure_symmDiff_le (f i ⁻¹' A) (f i ⁻¹' K) (g ⁻¹' K)) le_rfl
    _ < ((b/2)/2 + b/2) + (b/2)/2 := by
      rw [hferr,hgerr]
      exact ENNReal.add_lt_add (ENNReal.add_lt_add hsmall hi) hsmall
    _ = b := by
      rw [add_right_comm, ENNReal.add_halves, ENNReal.add_halves]

theorem continuous_compMeasurePreserving_of_preimage {X Z : Type*}
    [MeasurableSpace X] [TopologicalSpace Z] {μ : Measure X} [IsFiniteMeasure μ]
    (F : Z → X → X) (hF : ∀ z, MeasurePreserving (F z) μ μ)
    (ht : ∀ z (A : Set X), MeasurableSet A →
      Tendsto (fun t => μ (((F t) ⁻¹' A) ∆ ((F z) ⁻¹' A))) (𝓝 z) (𝓝 0)) :
    Continuous (fun (gf : Lp ℝ 1 μ × Z) => Lp.compMeasurePreserving (F gf.2) (hF gf.2) gf.1) := by
  have hfin : (1 : ℝ≥0∞) ≠ ∞ := ENNReal.one_ne_top
  have hpos : (1 : ℝ≥0∞) ≠ 0 := one_ne_zero
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1
    (Lp.simpleFunc.dense hfin) ?_ fun z => (Lp.isometry_compMeasurePreserving (hF z)).lipschitzWith
  intro f hf
  lift f to Lp.simpleFunc ℝ 1 μ using hf
  induction f using Lp.simpleFunc.induction hpos hfin with
  | add hfp hgp _ ihf ihg => exact ihf.add ihg
  | @indicatorConst c s hs hμs =>
    dsimp only [Lp.simpleFunc.coe_indicatorConst, Lp.indicatorConstLp_compMeasurePreserving]
    refine continuous_indicatorConstLp_set hfin fun z => ?_
    exact ht z s hs
#print axioms preimage_of_inMeasure
#print axioms continuous_compMeasurePreserving_of_preimage

abbrev IntervalL1 := Lp ℝ 1 intervalVol
def intervalLaw : Measure ℝ := intervalVol.map (Subtype.val : UnitI → ℝ)
instance : IsFiniteMeasure intervalLaw := intervalVol.isFiniteMeasure_map Subtype.val
abbrev LawL1 := {f : IntervalL1 // MeasurePreserving (f : UnitI → ℝ) intervalVol intervalLaw}
def clamp : ℝ → UnitI := projIcc 0 1 zero_le_one
theorem continuous_clamp : Continuous clamp := continuous_projIcc
theorem law_clamp (f : LawL1) :
    MeasurePreserving (clamp ∘ (f.1 : UnitI → ℝ)) intervalVol intervalVol := by
  refine ⟨continuous_clamp.measurable.comp f.2.measurable, ?_⟩
  rw [← Measure.map_map continuous_clamp.measurable f.2.measurable, f.2.map_eq, intervalLaw,
    Measure.map_map continuous_clamp.measurable measurable_subtype_coe]
  have h : (clamp ∘ (Subtype.val : UnitI → ℝ)) = id := funext (projIcc_val zero_le_one)
  rw [h, Measure.map_id]
theorem ae_mem_interval (f : LawL1) : ∀ᵐ x ∂intervalVol, (f.1 : UnitI → ℝ) x ∈ UnitI := by
  rw [ae_iff]
  change intervalVol ((f.1 : UnitI → ℝ) ⁻¹' UnitIᶜ) = 0
  rw [f.2.measure_preimage measurableSet_Icc.compl.nullMeasurableSet, intervalLaw,
    Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
  have h : (Subtype.val : UnitI → ℝ) ⁻¹' UnitIᶜ = ∅ := by
    ext x
    simp
  rw [h, measure_empty]
theorem clamp_ae (f : LawL1) :
    (fun x => (clamp (f.1 x)).1) =ᵐ[intervalVol] (f.1 : UnitI → ℝ) := by
  filter_upwards [ae_mem_interval f] with x hx
  exact congrArg (fun y : UnitI => y.1) (projIcc_of_mem zero_le_one hx)
theorem clamp_inMeasure {I : Type*} {l : Filter I} {f : I → IntervalL1} {g : IntervalL1}
    (h : Tendsto f l (𝓝 g)) :
    TendstoInMeasure intervalVol (fun i => clamp ∘ (f i : UnitI → ℝ)) l
      (clamp ∘ (g : UnitI → ℝ)) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 0)
    (h := fun i => intervalVol {x | ε ≤ dist (f i x) (g x)}) tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp (tendstoInMeasure_of_tendsto_Lp h) ε he) (fun _ => bot_le)
  intro i
  apply measure_mono
  intro x hx
  have hh := (LipschitzWith.projIcc (a := 0) (b := 1) zero_le_one).dist_le_mul (f i x) (g x)
  simp only [NNReal.coe_one,one_mul] at hh
  exact hx.trans hh

theorem preimage_of_LawL1 (z : LawL1) (A : Set UnitI) (hA : MeasurableSet A) :
    Tendsto (fun t : LawL1 => intervalVol (((clamp ∘ (t.1 : UnitI → ℝ)) ⁻¹' A) ∆
      ((clamp ∘ (z.1 : UnitI → ℝ)) ⁻¹' A))) (𝓝 z) (𝓝 0) := by
  apply preimage_of_inMeasure law_clamp (law_clamp z) _ hA
  exact clamp_inMeasure (continuous_subtype_val.tendsto z)

def lawComp (p : IntervalL1 × LawL1) : IntervalL1 :=
  Lp.compMeasurePreserving _ (law_clamp p.2) p.1

theorem continuous_lawComp : Continuous lawComp :=
  continuous_compMeasurePreserving_of_preimage _ law_clamp preimage_of_LawL1
#print axioms continuous_lawComp

theorem mpIntervalAsL1 (f : UnitI → UnitI) (hf : Measurable f) :
    MemLp (fun x => (f x).1) 1 intervalVol := by
  apply MemLp.of_bound (measurable_subtype_coe.comp hf).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    change ‖(f x).1‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (f x).2.1]
    exact (f x).2.2

def intervalIdL1 : IntervalL1 := (mpIntervalAsL1 id measurable_id).toLp Subtype.val

def inversePairSet : Set (LawL1 × LawL1) :=
    {p | lawComp (p.1.1, p.2) = intervalIdL1 ∧ lawComp (p.2.1, p.1) = intervalIdL1}

abbrev InversePairL1 := ↥inversePairSet

theorem inversePairSet_closed : IsClosed inversePairSet := by
  apply IsClosed.inter
  · exact isClosed_eq (continuous_lawComp.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) continuous_const
  · exact isClosed_eq (continuous_lawComp.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)) continuous_const

theorem lawComp_ae_iff (x y : LawL1) :
    lawComp (x.1,y) = intervalIdL1 ↔
      (fun t => clamp (x.1 (clamp (y.1 t)))) =ᵐ[intervalVol] id := by
  have ha := Lp.coeFn_compMeasurePreserving x.1 (law_clamp y)
  change (lawComp (x.1,y) : UnitI → ℝ) =ᵐ[intervalVol] (fun t => x.1 (clamp (y.1 t))) at ha
  have hi : (intervalIdL1 : UnitI → ℝ) =ᵐ[intervalVol] Subtype.val :=
    (mpIntervalAsL1 id measurable_id).coeFn_toLp
  have hc := (law_clamp y).quasiMeasurePreserving.ae (clamp_ae x)
  change (∀ᵐ t ∂intervalVol, (clamp (x.1 (clamp (y.1 t)))).1 = x.1 (clamp (y.1 t))) at hc
  constructor
  · intro h
    rw [h] at ha
    filter_upwards [hc,ha,hi] with t h₁ h₂ h₃
    exact Subtype.ext (h₁.trans (h₂.symm.trans h₃))
  · intro h
    apply Lp.ext
    filter_upwards [h,hc,ha,hi] with t h₀ h₁ h₂ h₃
    exact h₂.trans (h₁.symm.trans ((congrArg Subtype.val h₀).trans h₃.symm))

def inversePairToAE (p : InversePairL1) : AEPair intervalVol where
  f := clamp ∘ (p.1.1.1 : UnitI → ℝ)
  g := clamp ∘ (p.1.2.1 : UnitI → ℝ)
  mf := law_clamp p.1.1
  mg := law_clamp p.1.2
  left := (lawComp_ae_iff p.1.2 p.1.1).1 p.2.2
  right := (lawComp_ae_iff p.1.1 p.1.2).1 p.2.1

theorem continuous_inversePairToAE :
    @Continuous _ _ inferInstance (weakTopology intervalVol)
    (fun p : InversePairL1 => Quotient.mk _ (inversePairToAE p)) := by
  apply continuous_aeAut_of_preimage
  intro p A
  exact (preimage_of_LawL1 p.1.1 A.1 A.2).comp
    ((continuous_fst.comp continuous_subtype_val).tendsto p)
#print axioms inversePairSet_closed
#print axioms continuous_inversePairToAE

def mkLaw (f : UnitI → UnitI) (hf : MeasurePreserving f intervalVol intervalVol) : LawL1 := by
  refine ⟨(mpIntervalAsL1 f hf.measurable).toLp (Subtype.val ∘ f), ⟨(Lp.stronglyMeasurable _).measurable, ?_⟩⟩
  have h : ((mpIntervalAsL1 f hf.measurable).toLp (Subtype.val ∘ f) : UnitI → ℝ) =ᵐ[intervalVol] (Subtype.val ∘ f) :=
    (mpIntervalAsL1 f hf.measurable).coeFn_toLp
  rw [Measure.map_congr h,
    ← Measure.map_map measurable_subtype_coe hf.measurable, hf.map_eq]
  rfl

theorem clamp_mkLaw_ae (f : UnitI → UnitI) (hf : MeasurePreserving f intervalVol intervalVol) :
    (clamp ∘ ((mkLaw f hf).1 : UnitI → ℝ)) =ᵐ[intervalVol] f := by
  have H := (mpIntervalAsL1 f hf.measurable).coeFn_toLp
  filter_upwards [H] with x hx
  change (mkLaw f hf).1 x = (f x).1 at hx
  change clamp ((mkLaw f hf).1 x) = f x
  rw [hx]
  exact projIcc_val zero_le_one (f x)

theorem inversePair_surj : Function.Surjective
    (fun p : InversePairL1 => Quotient.mk (aeAutSetoid intervalVol) (inversePairToAE p)) := by
  intro q
  let T := q.out
  let x := mkLaw T.f T.mf
  let y := mkLaw T.g T.mg
  have hx := clamp_mkLaw_ae T.f T.mf
  have hy := clamp_mkLaw_ae T.g T.mg
  have H₁ : (fun t => clamp (x.1 (clamp (y.1 t)))) =ᵐ[intervalVol] id := by
    filter_upwards [(law_clamp y).quasiMeasurePreserving.ae hx, hy, T.right] with t h₁ h₂ h₃
    change clamp (x.1 (clamp (y.1 t))) = T.f (clamp (y.1 t)) at h₁
    change clamp (y.1 t) = T.g t at h₂
    exact h₁.trans ((congrArg T.f h₂).trans h₃)
  have H₂ : (fun t => clamp (y.1 (clamp (x.1 t)))) =ᵐ[intervalVol] id := by
    filter_upwards [(law_clamp x).quasiMeasurePreserving.ae hy, hx, T.left] with t h₁ h₂ h₃
    change clamp (y.1 (clamp (x.1 t))) = T.g (clamp (x.1 t)) at h₁
    change clamp (x.1 t) = T.f t at h₂
    exact h₁.trans ((congrArg T.g h₂).trans h₃)
  let p : InversePairL1 := ⟨(x,y), (lawComp_ae_iff x y).2 H₁, (lawComp_ae_iff y x).2 H₂⟩
  refine ⟨p, ?_⟩
  exact (Quotient.sound (s := aeAutSetoid intervalVol) ⟨hx,hy⟩).trans (Quotient.out_eq q)

instance : PolishSpace IntervalL1 := by
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  exact { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
instance : PolishSpace LawL1 := isClosed_prescribed_Lp_law.polishSpace
instance : PolishSpace InversePairL1 := inversePairSet_closed.polishSpace

theorem analytic_interval_quotient_squares :
    @MeasureTheory.AnalyticSet (AeAut intervalVol) (weakTopology intervalVol)
      (Set.range (fun q : AeAut intervalVol => aeComp q q)) := by
  letI := weakTopology intervalVol
  rw [← inversePair_surj.range_comp]
  exact analyticSet_range_of_polishSpace (continuous_aeSquare.comp continuous_inversePairToAE)
#print axioms inversePair_surj
#print axioms analytic_interval_quotient_squares
end A21Weak

