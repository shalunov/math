module
public import Mathlib.MeasureTheory.Integral.Regular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
public import Mathlib.Topology.Order.IsLUB

public section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
section ArbitraryDirectedRadonEnvelope
universe uw ui
variable {W : Type uw} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [T2Space W]
variable (m : Measure W) [IsFiniteMeasure m] [m.Regular]
variable {I : Type ui}

/-- Unlike arbitrary collections of null Borel sets, an arbitrary open union
of null sets stays null for a Radon law, also without metrizability. -/
theorem radon_arbitrary_open_union_null (U : I→Set W) (ho : ∀ i,IsOpen (U i))
    (hn : ∀ i,m (U i)=0) : m (⋃ i,U i)=0 := by
  apply le_antisymm ?_ zero_le
  by_contra! h
  obtain ⟨C,hC,hComp,hPos⟩ := (isOpen_iUnion ho).exists_lt_isCompact h
  obtain ⟨t,ht⟩ := hComp.elim_finite_subcover U ho hC
  have hEq : m (⋃ i∈t,U i)=0 :=
    (measure_biUnion_null_iff t.countable_toSet).2 (fun i _=>hn i)
  exact hPos.ne' (measure_mono_null ht hEq)

theorem radon_directed_select_decreasing {f : I→W→ℝ≥0∞}
    (hd : Directed (· ≥ ·) f) (u : ℕ→I) :
    ∃ v : ℕ→I, Antitone (fun n=>f (v n)) ∧ ∀ n,f (v n)≤f (u n) := by
  classical
  let v : ℕ→I := Nat.rec (u 0) (fun n i => (hd i (u (n+1))).choose)
  refine ⟨v,antitone_nat_of_succ_le (fun n=>?_),(fun n=>?_ )⟩
  · exact (hd (v n) (u (n+1))).choose_spec.1
  · cases n with
    | zero => exact le_rfl
    | succ n => exact (hd (v n) (u (n+1))).choose_spec.2

theorem radon_lintegral_uncountable_directed_iInf [Nonempty I] (f : I→W→ℝ≥0∞)
    (hf : ∀ i, Continuous (f i))
    (hfin : ∀ i, (∫⁻ x,f i x ∂m)≠∞)
    (hDir : Directed (· ≥ ·) f) :
    (∫⁻ w, ⨅ i,f i w ∂m) = ⨅ i,∫⁻ w,f i w ∂m := by
  classical
  let J (i : I) := ∫⁻ w,f i w ∂m
  let A := ⨅ i,J i
  obtain ⟨r,_,hT,hr⟩ := exists_seq_tendsto_sInf (range_nonempty J)
    (show BddBelow (range J) from ⟨0,fun _ _=>zero_le⟩)
  have hT' : Tendsto r atTop (𝓝 A) := by rwa [sInf_range] at hT
  choose u hu using hr
  obtain ⟨v,hv,hvu⟩ := radon_directed_select_decreasing hDir u
  let g (w : W) := ⨅ n, f (v n) w
  have hg : Measurable g := .iInf (fun n=>(hf (v n)).measurable)
  have hGI : (∫⁻ w,g w ∂m)=A := by
    unfold g
    rw [lintegral_iInf (fun n=>(hf (v n)).measurable) hv (hfin (v 0))]
    apply le_antisymm
    · apply ge_of_tendsto hT'
      apply Eventually.of_forall
      intro n
      have hh : J (v n)≤J (u n) := lintegral_mono (hvu n)
      exact (iInf_le (fun k=>J (v k)) n).trans (hh.trans_eq (hu n))
    · exact le_iInf (fun n=>iInf_le J (v n))
  have hBelow (i : I) : g ≤ᵐ[m] f i := by
    let h (n : ℕ) (w : W) := f (v n) w ⊓ f i w
    have hm : ∀ n,Measurable (h n) := fun n=>(hf (v n)).measurable.inf (hf i).measurable
    have hAnti : Antitone h := fun n j hnj w=>inf_le_inf_right _ (hv hnj w)
    have hInf : (fun w=>g w ⊓ f i w)=(fun w=>⨅ n,h n w) := by
      funext w
      calc
        g w ⊓ f i w = (⨅ n,f (v n) w) ⊓ (⨅ _ : ℕ,f i w) := by simp [g]
        _ = _ := iInf_inf_eq.symm
    have hh : A ≤ ∫⁻ w, g w ⊓ f i w ∂m := by
      rw [hInf,lintegral_iInf hm hAnti]
      · apply le_iInf
        intro n
        obtain ⟨k,hk₁,hk₂⟩ := hDir (v n) i
        exact (iInf_le J k).trans (lintegral_mono (fun w=>le_inf (hk₁ w) (hk₂ w)))
      · exact ne_top_of_le_ne_top (hfin (v 0)) (lintegral_mono (fun _=>inf_le_left))
    have hfG : (∫⁻ w,g w⊓f i w ∂m)≠∞ :=
      ne_top_of_le_ne_top (hfin i) (lintegral_mono (fun _=>inf_le_right))
    have he := ae_eq_of_ae_le_of_lintegral_le
      (ae_of_all m (fun w=>inf_le_left : ∀ w,g w⊓f i w≤g w)) hfG hg.aemeasurable (by rw [hGI]; exact hh)
    filter_upwards [he] with w hw
    exact hw ▸ inf_le_right
  let U (q : ℚ) (i : I) := {w | f i w < (Real.toNNReal (q:ℝ):ℝ≥0∞)}
  let B (q : ℚ) := {w | (Real.toNNReal (q:ℝ):ℝ≥0∞) < g w}
  have hBm (q : ℚ) : MeasurableSet (B q) := measurableSet_lt measurable_const hg
  have hCut (q : ℚ) : m ((⋃ i,U q i)∩B q)=0 := by
    letI : (m.restrict (B q)).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    have hOp (i : I) : IsOpen (U q i) := isOpen_lt (hf i) continuous_const
    have hN (i : I) : m.restrict (B q) (U q i)=0 := by
      rw [Measure.restrict_apply (hOp i).measurableSet]
      apply measure_mono_null _ (show m {w | ¬ g w≤f i w}=0 from ae_iff.mp (hBelow i))
      exact fun w hw=>not_le.mpr (hw.1.trans hw.2)
    have hh := radon_arbitrary_open_union_null (m.restrict (B q)) (U q) hOp hN
    rwa [Measure.restrict_apply (isOpen_iUnion hOp).measurableSet] at hh
  have hae : ∀ᵐ w ∂m, w∉⋃ q : ℚ,(⋃ i,U q i)∩B q := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using measure_iUnion_null hCut
  have hEq : (fun w=>⨅ i,f i w)=ᵐ[m] g := by
    filter_upwards [hae] with w hw
    apply le_antisymm (le_iInf (fun n=>iInf_le (fun i=>f i w) (v n)))
    by_contra! h
    obtain ⟨q,_,hq₁,hq₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    obtain ⟨i,hi⟩ : ∃ i, f i w < (Real.toNNReal (q:ℝ):ℝ≥0∞) := iInf_lt_iff.mp hq₁
    exact hw (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨i,hi⟩,hq₂⟩)
  exact (lintegral_congr_ae hEq).trans hGI

#print axioms radon_arbitrary_open_union_null
#print axioms radon_lintegral_uncountable_directed_iInf
end ArbitraryDirectedRadonEnvelope
section CompactRadonCharts
universe uW uY
variable {W : Type uW} {Y : Type uY}
variable [TopologicalSpace W] [CompactSpace W] [T2Space W]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace Y] [BorelSpace Y]

/-- Throughout this section the product carries its full topology-derived Borel
sigma field. No second countability or identification with the product sigma
field is being used. -/
local instance (priority := 10000) fullProductBorel : MeasurableSpace (W×Y) := borel _
local instance (priority := 10000) fullProductBorelSpace : BorelSpace (W×Y) := ⟨rfl⟩

variable (K : W→Measure Y) [∀ w,IsFiniteMeasure (K w)]

def RadonKernelChartContinuous : Prop :=
  ∀ f : C(Y,ℝ), Continuous (fun w=>∫ y,f y ∂K w)

theorem compact_radon_chart_continuous_integral {M : ℝ≥0}
    (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (hK : RadonKernelChartContinuous K) (F : C(W×Y,ℝ)) :
    Continuous (fun w=>∫ y,F (w,y) ∂K w) := by
  apply continuous_iff_continuousAt.mpr
  intro w₀
  let BF := F.curry
  let H (w : W) := ∫ y,BF w y ∂K w
  change Tendsto H (𝓝 w₀) (𝓝 (H w₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hBF : Tendsto (fun w=>‖BF w-BF w₀‖) (𝓝 w₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp BF.continuous.continuousAt
  have hKF : Tendsto (fun w=>‖(∫ y,BF w₀ y ∂K w)-(∫ y,BF w₀ y ∂K w₀)‖) (𝓝 w₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hK (BF w₀)).continuousAt
  have hSum : Tendsto (fun w=>(M:ℝ)*‖BF w-BF w₀‖+
      ‖(∫ y,BF w₀ y ∂K w)-(∫ y,BF w₀ y ∂K w₀)‖) (𝓝 w₀) (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (tendsto_const_nhds.mul hBF).add hKF
  apply squeeze_zero (fun w=>norm_nonneg _) _ hSum
  intro w
  have hd (y : Y) : ‖BF w y-BF w₀ y‖≤‖BF w-BF w₀‖ :=
    ContinuousMap.norm_coe_le_norm (BF w-BF w₀) y
  have hImp := norm_integral_le_of_norm_le_const (μ:=K w) (ae_of_all _ hd)
  rw [integral_sub ((BF w).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((BF w₀).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hImp
  have hhM : (K w).real univ≤(M:ℝ) :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top (hM w)).trans_eq (ENNReal.coe_toReal M)
  calc
    _ ≤ ‖H w-(∫ y,BF w₀ y ∂K w)‖+‖(∫ y,BF w₀ y ∂K w)-(∫ y,BF w₀ y ∂K w₀)‖ := by
      rw [←show H w-(∫ y,BF w₀ y ∂K w)+( (∫ y,BF w₀ y ∂K w)-(∫ y,BF w₀ y ∂K w₀))
        =H w-H w₀ by dsimp [H];ring]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add
      (hImp.trans ((mul_le_mul_of_nonneg_left hhM (norm_nonneg _)).trans_eq (mul_comm _ _))) le_rfl

variable (m : Measure W) [IsFiniteMeasure m]

def compactRadonChartIntegrate {M : ℝ≥0} (hM : ∀ w,K w univ≤(M:ℝ≥0∞))
    (hK : RadonKernelChartContinuous K) : C_c(W×Y,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun F := ∫ w,(∫ y,F (w,y) ∂K w) ∂m
      map_add' F G := by
        have hadd (w : W) : (∫ y,(F+G) (w,y) ∂K w) =
            (∫ y,F (w,y) ∂K w)+(∫ y,G (w,y) ∂K w) := by
          exact integral_add'
            ((F.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((G.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        simp_rw [hadd]
        exact integral_add'
          ((compact_radon_chart_continuous_integral K hM hK F.toContinuousMap).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((compact_radon_chart_continuous_integral K hM hK G.toContinuousMap).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' c F := by simp only [CompactlySupportedContinuousMap.smul_apply, integral_smul,
        RingHom.id_apply] }
    (fun _ hF=>integral_nonneg (fun _=>integral_nonneg (fun _=>hF _)))

def compactRadonChartLaw {M : ℝ≥0} (hM : ∀ w,K w univ≤(M:ℝ≥0∞))
    (hK : RadonKernelChartContinuous K) : Measure (W×Y) :=
  RealRMK.rieszMeasure (compactRadonChartIntegrate K m hM hK)

instance compactRadonChartLaw_regular {M : ℝ≥0} (hM : ∀ w,K w univ≤(M:ℝ≥0∞))
    (hK : RadonKernelChartContinuous K) : (compactRadonChartLaw K m hM hK).Regular := by
  unfold compactRadonChartLaw
  infer_instance

theorem compactRadonChartLaw_integral {M : ℝ≥0} (hM : ∀ w,K w univ≤(M:ℝ≥0∞))
    (hK : RadonKernelChartContinuous K) (F : C(W×Y,ℝ)) :
    ∫ a,F a ∂compactRadonChartLaw K m hM hK = ∫ w,(∫ y,F (w,y) ∂K w) ∂m :=
  RealRMK.integral_rieszMeasure _ ⟨F,HasCompactSupport.of_compactSpace _⟩

#print axioms compact_radon_chart_continuous_integral
#print axioms compactRadonChartLaw_integral
variable [∀ w,(K w).Regular] [m.Regular]

def compactRadonSection (H : Set (W×Y)) (w : W) : Set Y := (fun y=>(w,y)) ⁻¹' H

abbrev CompactRadonUpperTests (H : Set (W×Y)) :=
  {F : C(W×Y,ℝ) // (∀ x,F x∈Icc (0:ℝ) 1) ∧ EqOn F 1 H}

instance compactRadonUpperTests_nonempty (H : Set (W×Y)) :
    Nonempty (CompactRadonUpperTests H) := ⟨⟨1,fun _=>by simp,fun _ _=>rfl⟩⟩

theorem compact_section_closed (H : Set (W×Y)) (hH : IsCompact H) (w : W) :
    IsClosed (compactRadonSection H w) :=
  hH.isClosed.preimage (continuous_const.prodMk continuous_id)

theorem compactRadonIntegral_upperTests (Γ : Measure (W×Y)) [Γ.Regular] (H : Set (W×Y))
    (hH : IsCompact H) :
    Γ H=⨅ F : CompactRadonUpperTests H, ENNReal.ofReal (∫ a,F.val a ∂Γ) := by
  apply le_antisymm
  · apply le_iInf
    intro F
    apply (F.val.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).measure_le_integral
    · exact ae_of_all Γ (fun x => (F.prop.1 x).1)
    · intro x hx
      exact (le_of_eq (F.prop.2 hx).symm)
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨O,hHO,hO,hR⟩ := hH.exists_isOpen_lt_of_lt r hr
    obtain ⟨F,hFc,hFh,hFo,hRng⟩ := exists_continuous_one_zero_of_isCompact hH
      hO.isClosed_compl (disjoint_compl_right_iff_subset.mpr hHO)
    refine iInf_lt_iff.mpr ⟨⟨F,hRng,hFc⟩,?_⟩
    exact (integral_le_measure (fun x _=>(hRng x).2) (fun x hx=>(hFh hx).le)).trans_lt hR

theorem compactRadonSection_measure_upperTests (H : Set (W×Y)) (hH : IsCompact H) (w : W) :
    K w (compactRadonSection H w) =
      ⨅ F : CompactRadonUpperTests H, ENNReal.ofReal (∫ y,F.val (w,y) ∂K w) := by
  have hC := (compact_section_closed H hH w).isCompact
  apply le_antisymm
  · apply le_iInf
    intro F
    apply ((F.val.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).measure_le_integral
    · exact ae_of_all _ (fun y=>(F.prop.1 (w,y)).1)
    · intro y hy
      exact (le_of_eq (F.prop.2 hy).symm)
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨U,hU,hOpen,hSmall⟩ := hC.exists_isOpen_lt_of_lt r hr
    let B : Set (W×Y) := {w} ×ˢ Uᶜ
    have hB : IsClosed B := isClosed_singleton.prod hOpen.isClosed_compl
    have hDis : Disjoint H B := by
      apply disjoint_left.mpr
      rintro ⟨x,y⟩ hx ⟨hxw,hyU⟩
      have he : x=w := hxw
      subst x
      exact hyU (hU hx)
    obtain ⟨F,hFH,hFB,_,hRng⟩ := exists_continuous_one_zero_of_isCompact hH hB hDis
    refine iInf_lt_iff.mpr ⟨⟨F,hRng,hFH⟩,?_⟩
    exact (integral_le_measure (fun y _=>(hRng (w,y)).2)
      (fun y hy=>(hFB (show (w,y)∈B from ⟨rfl,hy⟩)).le)).trans_lt hSmall

theorem compact_radon_chart_integral_measurable {M : ℝ≥0}
    (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (hK : RadonKernelChartContinuous K)
    (H : Set (W×Y)) (hH : IsCompact H) :
    Measurable (fun w=>K w (compactRadonSection H w)) := by
  apply measurable_of_Iio
  intro t
  have he : (fun w=>K w (compactRadonSection H w)) ⁻¹' Iio t =
      ⋃ F : CompactRadonUpperTests H, {w | ENNReal.ofReal (∫ y,F.val (w,y) ∂K w)<t} := by
    ext w
    simp [compactRadonSection_measure_upperTests K H hH w, iInf_lt_iff]
  rw [he]
  exact (isOpen_iUnion (fun F : CompactRadonUpperTests H=>isOpen_lt
    (ENNReal.continuous_ofReal.comp (compact_radon_chart_continuous_integral K hM hK F.val))
    continuous_const)).measurableSet

theorem compact_radon_chart_law_compact {M : ℝ≥0}
    (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (hK : RadonKernelChartContinuous K)
    (H : Set (W×Y)) (hH : IsCompact H) :
    compactRadonChartLaw K m hM hK H =
      ∫⁻ w, K w (compactRadonSection H w) ∂m := by
  rw [compactRadonIntegral_upperTests _ H hH]
  simp_rw [compactRadonSection_measure_upperTests K H hH]
  let f (F : CompactRadonUpperTests H) (w : W) := ENNReal.ofReal (∫ y,F.val (w,y) ∂K w)
  have hfc (F : CompactRadonUpperTests H) : Continuous (f F) :=
    ENNReal.continuous_ofReal.comp (compact_radon_chart_continuous_integral K hM hK F.val)
  have hMass (w : W) : (K w).real univ≤(M:ℝ) :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top (hM w)).trans_eq (ENNReal.coe_toReal M)
  have hfb (F : CompactRadonUpperTests H) (w : W) : f F w≤(M:ℝ≥0∞) := by
    have h := integral_mono (μ:=K w)
      ((F.val.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (integrable_const (1:ℝ)) (fun y => (F.prop.1 (w,y)).2)
    rw [integral_const,smul_eq_mul,mul_one] at h
    exact (ENNReal.ofReal_le_ofReal (h.trans (hMass w))).trans_eq ENNReal.ofReal_coe_nnreal
  have hfin (F : CompactRadonUpperTests H) : (∫⁻ w,f F w ∂m)≠∞ := by
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      ((lintegral_mono (hfb F)).trans_eq (lintegral_const _))
  have hDir : Directed (· ≥ ·) f := by
    intro F G
    let h : C(W×Y,ℝ) := ⟨fun a=>min (F.val a) (G.val a), F.val.continuous.min G.val.continuous⟩
    have hh (a : W×Y) : h a∈Icc (0:ℝ) 1 :=
      ⟨le_min (F.prop.1 a).1 (G.prop.1 a).1,(min_le_left _ _).trans (F.prop.1 a).2⟩
    have hh' : EqOn h 1 H := by
      intro a ha
      change min (F.val a) (G.val a)=(1:ℝ)
      rw [F.prop.2 ha,G.prop.2 ha,min_self]
      rfl
    refine ⟨⟨h,hh,hh'⟩,?_,?_⟩
    · intro w
      apply ENNReal.ofReal_le_ofReal
      apply integral_mono
        ((h.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((F.val.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      exact fun _=>min_le_left _ _
    · intro w
      apply ENNReal.ofReal_le_ofReal
      apply integral_mono
        ((h.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((G.val.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      exact fun _=>min_le_right _ _
  change _=(∫⁻ w,⨅ F,f F w ∂m)
  rw [radon_lintegral_uncountable_directed_iInf m f hfc hfin hDir]
  apply iInf_congr
  intro F
  rw [compactRadonChartLaw_integral K m hM hK]
  exact ofReal_integral_eq_lintegral_ofReal
    ((compact_radon_chart_continuous_integral K hM hK F.val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (ae_of_all m (fun w=>integral_nonneg (fun y=>(F.prop.1 (w,y)).1)))

#print axioms compact_radon_chart_law_compact
theorem compact_radon_chart_fst_le {M : ℝ≥0}
    (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (hK : RadonKernelChartContinuous K) :
    (compactRadonChartLaw K m hM hK).map Prod.fst ≤ (M:ℝ≥0∞) • m := by
  let Γ := compactRadonChartLaw K m hM hK
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply continuous_fst.measurable hB,Measure.smul_apply]
  apply le_of_forall_lt
  intro r hr
  have hF : MeasurableSet ((Prod.fst : W×Y→W) ⁻¹' B) := continuous_fst.measurable hB
  obtain ⟨H,hH,hComp,hMass⟩ := hF.exists_lt_isCompact_of_ne_top (μ:=Γ)
    (measure_ne_top Γ _) hr
  let C := Prod.fst '' H
  have hC : IsCompact C := hComp.image continuous_fst
  have hCB : C⊆B := image_subset_iff.mpr hH
  have hh : H⊆C ×ˢ (univ : Set Y) := fun a ha=>⟨mem_image_of_mem _ ha,mem_univ _⟩
  have hp := compact_radon_chart_law_compact K m hM hK
    (C ×ˢ (univ : Set Y)) (hC.prod isCompact_univ)
  have hLin : (∫⁻ w,K w (compactRadonSection (C ×ˢ (univ : Set Y)) w) ∂m)≤(M:ℝ≥0∞)*m C := by
    calc
      _ ≤ ∫⁻ w,C.indicator (fun _=>(M:ℝ≥0∞)) w ∂m := by
        apply lintegral_mono
        intro w
        by_cases hw : w∈C
        · have hEq : compactRadonSection (C ×ˢ (univ : Set Y)) w=univ := by
            ext y; simp [compactRadonSection,hw]
          simpa only [hEq,indicator_of_mem hw] using hM w
        · have hEq : compactRadonSection (C ×ˢ (univ : Set Y)) w=∅ := by
            ext y; simp [compactRadonSection,hw]
          simp [hEq,hw]
      _ = _ := by rw [lintegral_indicator hC.measurableSet,lintegral_const,Measure.restrict_apply_univ]
  change r < (M:ℝ≥0∞)*m B
  exact hMass.trans_le ((measure_mono hh).trans (hp.trans_le (hLin.trans (by gcongr))))

theorem compact_radon_chart_left_restrict {M : ℝ≥0}
    (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (hK : RadonKernelChartContinuous K)
    (B : Set W) (hB : MeasurableSet B) (H : Set (W×Y)) (hH : IsCompact H) :
    (compactRadonChartLaw K m hM hK).restrict ((Prod.fst : W×Y→W) ⁻¹' B) H =
      ∫⁻ w,K w (compactRadonSection H w) ∂m.restrict B := by
  let Γ := compactRadonChartLaw K m hM hK
  let h (w : W) := K w (compactRadonSection H w)
  have hBd (w : W) : h w≤(M:ℝ≥0∞) := (measure_mono (subset_univ _)).trans (hM w)
  have hDom := compact_radon_chart_fst_le K m hM hK
  have hR (A : Set W) (hA : MeasurableSet A) : Γ ((Prod.fst : W×Y→W) ⁻¹' A)≤(M:ℝ≥0∞)*m A := by
    have hh := Measure.le_iff.mp hDom A hA
    rw [Measure.map_apply continuous_fst.measurable hA,Measure.smul_apply] at hh
    exact hh
  have hC (C : Set W) (hC : IsCompact C) :
      Γ (H ∩ (Prod.fst : W×Y→W) ⁻¹' C) = ∫⁻ w,h w ∂m.restrict C := by
    have ha := compact_radon_chart_law_compact K m hM hK (H∩(Prod.fst : W×Y→W) ⁻¹' C)
      (hH.inter_right (hC.isClosed.preimage continuous_fst))
    rw [←lintegral_indicator hC.measurableSet,ha]
    apply lintegral_congr
    intro w
    by_cases hw : w∈C
    · have hEq : compactRadonSection (H∩(Prod.fst : W×Y→W) ⁻¹' C) w = compactRadonSection H w := by
        ext y
        simp [compactRadonSection,hw]
      simp [hEq,hw,h]
    · have hEq : compactRadonSection (H∩(Prod.fst : W×Y→W) ⁻¹' C) w = ∅ := by
        ext y
        simp [compactRadonSection,hw]
      simp [hEq,hw]
  rw [Measure.restrict_apply hH.measurableSet]
  change Γ (H∩(Prod.fst : W×Y→W) ⁻¹' B)=(∫⁻ w,h w ∂m.restrict B)
  have hAp (ε : ℝ≥0) (hε : 0<ε) :
      ∃ C ⊆ B,IsCompact C ∧ (M:ℝ≥0∞)*m (B \ C)≤ε := by
    let δ : ℝ≥0 := ε/(M+1)
    have hδ : 0<δ := by dsimp [δ]; positivity
    obtain ⟨C,hCB,hCc,hSmall⟩ := hB.exists_isCompact_sdiff_lt (μ:=m) (measure_ne_top _ _)
      (show (δ:ℝ≥0∞)≠0 by exact_mod_cast hδ.ne')
    have hδB : M*δ≤ε := by
      dsimp [δ]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (show 0<M+1 by positivity)).mpr
      rw [mul_comm M ε]
      exact mul_le_mul_of_nonneg_left le_self_add zero_le
    refine ⟨C,hCB,hCc,?_⟩
    calc
      _ ≤ (M:ℝ≥0∞)*(δ:ℝ≥0∞) := by gcongr
      _ ≤ (ε:ℝ≥0∞) := by exact_mod_cast hδB
  have hNear (C : Set W) (hCB : C⊆B) (hCc : IsCompact C) :
      Γ (H∩(Prod.fst : W×Y→W) ⁻¹' B) ≤
        Γ (H∩(Prod.fst : W×Y→W) ⁻¹' C)+(M:ℝ≥0∞)*m (B \ C) := by
    have he : H∩(Prod.fst : W×Y→W) ⁻¹' B ⊆
        (H∩(Prod.fst : W×Y→W) ⁻¹' C) ∪ (Prod.fst : W×Y→W) ⁻¹' (B \ C) := by
      intro x hx
      by_cases h₁ : x.1∈C
      · exact Or.inl ⟨hx.1,h₁⟩
      · exact Or.inr ⟨hx.2,h₁⟩
    exact (measure_mono he).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (hR _ (hB.diff hCc.measurableSet))))
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨C,hCB,hCc,hεC⟩ := hAp ε hε
    apply (hNear C hCB hCc).trans
    rw [hC C hCc]
    exact add_le_add (lintegral_mono' (Measure.restrict_mono hCB le_rfl) le_rfl) hεC
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨C,hCB,hCc,hεC⟩ := hAp ε hε
    have he : (∫⁻ w,h w ∂m.restrict B) =
        (∫⁻ w,h w ∂m.restrict C)+(∫⁻ w,h w ∂m.restrict (B \ C)) := by
      have hd : Disjoint C (B \ C) := disjoint_left.mpr fun _ hw ht=>ht.2 hw
      have hh := Measure.restrict_union (μ:=m) hd (hB.diff hCc.measurableSet)
      rw [union_sdiff_self,union_eq_right.mpr hCB] at hh
      rw [←lintegral_add_measure,hh]
    rw [he,←hC C hCc]
    apply add_le_add (measure_mono (inter_subset_inter_right _ (preimage_mono hCB)))
    exact ((lintegral_mono hBd).trans_eq (by rw [lintegral_const,Measure.restrict_apply_univ])).trans hεC

#print axioms compact_radon_chart_fst_le
#print axioms compact_radon_chart_left_restrict
theorem finiteRadon_comap_closedEmbedding {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    {e : Z→W} (he : Topology.IsClosedEmbedding e) :
    IsFiniteMeasure (m.comap e) ∧ (m.comap e).Regular := by
  have hb := he.measurableEmbedding
  letI : IsFiniteMeasure (m.comap e) := ⟨by
    rw [hb.comap_apply]
    exact measure_lt_top m _⟩
  letI : (m.comap e).InnerRegular :=
    ⟨(Measure.InnerRegular.innerRegular (μ:=m)).comap hb
      (fun _ hU=>hb.measurableSet_image.mpr hU)
      (fun _ _ hL=>he.isCompact_preimage hL)⟩
  exact ⟨inferInstance,inferInstance⟩

theorem radon_section_aemeasurable_pieces {M : ℝ≥0}
    (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (C : ℕ→Set W) (hC : ∀ n,IsCompact (C n))
    (hFull : m (⋃ n,C n)ᶜ=0)
    (hK : ∀ n, RadonKernelChartContinuous (fun w : C n=>K w.val))
    (H : Set (W×Y)) (hH : IsCompact H) :
    AEMeasurable (fun w=>K w (compactRadonSection H w)) m := by
  letI (n : ℕ) : CompactSpace (C n) := isCompact_iff_compactSpace.mp (hC n)
  have hOn : ∀ᵐ w ∂m,w∈⋃ n,C n := ae_iff.mpr hFull
  rw [←Measure.restrict_eq_self_of_ae_mem hOn]
  apply AEMeasurable.iUnion
  intro n
  apply aemeasurable_restrict_of_measurable_subtype (hC n).measurableSet
  let e (x : (C n)×Y) : W×Y := (x.1.val,x.2)
  have he : Continuous e := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hComp : IsCompact (e ⁻¹' H) := (hH.isClosed.preimage he).isCompact
  exact compact_radon_chart_integral_measurable (fun w : C n=>K w.val)
    (fun w=>hM w.val) (hK n) (e ⁻¹' H) hComp

theorem compact_radon_chart_assemble {M : ℝ≥0} (hM : ∀ w,K w univ≤(M:ℝ≥0∞))
    (C : ℕ→Set W) (hC : ∀ n,IsCompact (C n))
    (hFull : m (⋃ n,C n)ᶜ=0)
    (hK : ∀ n,RadonKernelChartContinuous (fun w : C n=>K w.val)) :
    ∃ Γ : Measure (W×Y), Γ.Regular ∧ IsFiniteMeasure Γ ∧
      ∀ (B : Set W),MeasurableSet B→∀ (H : Set (W×Y)),IsCompact H→
        Γ.restrict ((Prod.fst : W×Y→W) ⁻¹' B) H =
          ∫⁻ w,K w (compactRadonSection H w) ∂m.restrict B := by
  classical
  letI (n : ℕ) : CompactSpace (C n) := isCompact_iff_compactSpace.mp (hC n)
  let D : ℕ→Set W := disjointed C
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed (fun j=>(hC j).measurableSet) n
  have hDC (n : ℕ) : D n⊆C n := disjointed_subset C n
  have hDU : (⋃ n,D n)=(⋃ n,C n) := iUnion_disjointed
  have hOn : ∀ᵐ w ∂m,w∈⋃ n,D n := ae_iff.mpr (by rwa [hDU])
  have hSum : Measure.sum (fun n=>m.restrict (D n))=m := by
    rw [←Measure.restrict_iUnion (disjoint_disjointed C) hD,Measure.restrict_eq_self_of_ae_mem hOn]
  let u (n : ℕ) : C n→W := Subtype.val
  have hu (n : ℕ) : MeasurableEmbedding (u n) := MeasurableEmbedding.subtype_coe (hC n).measurableSet
  let m₀ (n : ℕ) : Measure (C n) := (m.restrict (D n)).comap (u n)
  have hV (n : ℕ) : IsFiniteMeasure (m₀ n) ∧ (m₀ n).Regular := by
    letI : (m.restrict (D n)).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    exact finiteRadon_comap_closedEmbedding (m.restrict (D n)) (hC n).isClosed.isClosedEmbedding_subtypeVal
  letI (n : ℕ) : IsFiniteMeasure (m₀ n) := (hV n).1
  letI (n : ℕ) : (m₀ n).Regular := (hV n).2
  have hMap (n : ℕ) : (m₀ n).map (u n)=m.restrict (D n) := by
    dsimp only [m₀,u]
    rw [map_comap_subtype_coe (hC n).measurableSet, Measure.restrict_restrict (hC n).measurableSet,
      inter_eq_right.mpr (hDC n)]
  let e (n : ℕ) : (C n)×Y→W×Y := fun a=>(u n a.1,a.2)
  have he (n : ℕ) : Continuous (e n) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let Γ₀ (n : ℕ) : Measure ((C n)×Y) := compactRadonChartLaw (fun w : C n=>K w.val)
    (m₀ n) (fun w=>hM w.val) (hK n)
  let Γ₁ (n : ℕ) : Measure (W×Y) := (Γ₀ n).map (e n)
  let Γ : Measure (W×Y) := Measure.sum Γ₁
  letI (n : ℕ) : (Γ₀ n).Regular := compactRadonChartLaw_regular _ _ _ _
  letI (n : ℕ) : (Γ₁ n).InnerRegular := Measure.InnerRegular.map_of_continuous (he n)
  have hAsm (B : Set W) (hB : MeasurableSet B) (H : Set (W×Y)) (hH : IsCompact H) :
      Γ.restrict ((Prod.fst : W×Y→W) ⁻¹' B) H =
        ∫⁻ w,K w (compactRadonSection H w) ∂m.restrict B := by
    let g (w : W) := K w (compactRadonSection H w)
    have hP : MeasurableSet ((Prod.fst : W×Y→W) ⁻¹' B) := continuous_fst.measurable hB
    rw [←hSum,Measure.restrict_sum _ hB,lintegral_sum_measure,
      Measure.restrict_apply hH.measurableSet,show Γ=Measure.sum Γ₁ from rfl,
      Measure.sum_apply _ (hH.measurableSet.inter hP)]
    apply tsum_congr
    intro n
    let Hₙ := e n ⁻¹' H
    let Bₙ := u n ⁻¹' B
    have hHₙ : IsCompact Hₙ := (hH.isClosed.preimage (he n)).isCompact
    have hBₙ : MeasurableSet Bₙ := (hu n).measurable hB
    have heq : e n ⁻¹' (H∩((Prod.fst : W×Y→W) ⁻¹' B)) =
        Hₙ ∩ ((Prod.fst : (C n)×Y→C n) ⁻¹' Bₙ) := rfl
    have hF := compact_radon_chart_left_restrict (fun w : C n=>K w.val) (m₀ n)
      (fun w=>hM w.val) (hK n) Bₙ hBₙ Hₙ hHₙ
    rw [Measure.restrict_apply hHₙ.measurableSet] at hF
    change (Γ₀ n).map (e n) (H∩_)=(∫⁻ w,g w ∂(m.restrict (D n)).restrict B)
    rw [Measure.map_apply (he n).measurable (hH.measurableSet.inter hP),heq]
    change (Γ₀ n) (Hₙ∩_) = _
    rw [hF,←hMap n,Measure.restrict_map (hu n).measurable hB,(hu n).lintegral_map]
    rfl
  have hMass : Γ univ≤(M:ℝ≥0∞)*m univ := by
    have heq := hAsm univ MeasurableSet.univ univ isCompact_univ
    simp only [preimage_univ,Measure.restrict_univ] at heq
    rw [heq]
    exact (lintegral_mono (fun w=>(measure_mono (subset_univ _)).trans (hM w))).trans_eq (lintegral_const _)
  letI : IsFiniteMeasure Γ := ⟨hMass.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top m _))⟩
  letI : Γ.InnerRegular := by change (Measure.sum Γ₁).InnerRegular; infer_instance
  exact ⟨Γ,inferInstance,inferInstance,hAsm⟩

/-- Lemma 11.9.1 on the full Borel field of a compact Hausdorff product. -/
theorem printed_compact_sections_of_positive_radon_kernel {M : ℝ≥0}
    (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (C : ℕ→Set W) (hC : ∀ n,IsCompact (C n))
    (hFull : m (⋃ n,C n)ᶜ=0)
    (hK : ∀ n,RadonKernelChartContinuous (fun w : C n=>K w.val)) :
    ∃ Γ : Measure (W×Y),Γ.Regular ∧ IsFiniteMeasure Γ ∧
      (∀ H : Set (W×Y),IsCompact H→
        Γ H=∫⁻ w,K w (compactRadonSection H w) ∂m) ∧
      (∀ (H : ℕ→Set (W×Y)), Monotone H→(∀ n,IsCompact (H n))→
        Γ (⋃ n,H n)=∫⁻ w,K w (compactRadonSection (⋃ n,H n) w) ∂m) ∧
      (∀ (B : Set W),MeasurableSet B→
        ∀ H : Set (W×Y),IsCompact H→
          Γ.restrict ((Prod.fst : W×Y→W) ⁻¹' B) H=
            ∫⁻ w,K w (compactRadonSection H w) ∂m.restrict B) := by
  obtain ⟨Γ,hR,hF,hRestr⟩ := compact_radon_chart_assemble K m hM C hC hFull hK
  have hComp (H : Set (W×Y)) (hH : IsCompact H) :
      Γ H=∫⁻ w,K w (compactRadonSection H w) ∂m := by
    simpa only [preimage_univ,Measure.restrict_univ] using hRestr univ MeasurableSet.univ H hH
  refine ⟨Γ,hR,hF,hComp,?_,hRestr⟩
  intro H hMono hH
  have he (w : W) : K w (compactRadonSection (⋃ n,H n) w)=
      ⨆ n,K w (compactRadonSection (H n) w) := by
    simp only [compactRadonSection,preimage_iUnion]
    have he : Monotone (fun n=>(fun y=>(w,y)) ⁻¹' H n) := by
      intro i j hij
      exact preimage_mono (hMono hij)
    exact he.measure_iUnion
  rw [hMono.measure_iUnion]
  simp_rw [he,hComp _ (hH _)]
  symm
  apply lintegral_iSup'
  · intro n
    exact radon_section_aemeasurable_pieces K m hM C hC hFull hK _ (hH n)
  · apply ae_of_all
    intro w i j hij
    exact measure_mono (preimage_mono (hMono hij))

#print axioms printed_compact_sections_of_positive_radon_kernel
theorem radon_kernel_section_equations_real {M : ℝ≥0}
    (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (C : ℕ→Set W) (hC : ∀ n,IsCompact (C n))
    (hFull : m (⋃ n,C n)ᶜ=0)
    (hK : ∀ n,RadonKernelChartContinuous (fun w : C n=>K w.val)) :
    ∃ Γ : Measure (W×Y), Γ.Regular ∧ IsFiniteMeasure Γ ∧
      ∀ (B : Set W), MeasurableSet B→
        let Γ_B := Γ.restrict ((Prod.fst : W×Y→W) ⁻¹' B)
        Γ_B.Regular ∧
        (∀ H : Set (W×Y), IsCompact H →
          Γ_B.real H = ∫ w, (K w).real (compactRadonSection H w) ∂m.restrict B) ∧
        (∀ (H : ℕ→Set (W×Y)), Monotone H→(∀ n,IsCompact (H n))→
          Γ_B.real (⋃ n,H n) = ∫ w, (K w).real (compactRadonSection (⋃ n,H n) w) ∂m.restrict B) := by
  obtain ⟨Γ,hReg,hFin,_,_,hRestr⟩ :=
    printed_compact_sections_of_positive_radon_kernel K m hM C hC hFull hK
  letI := hReg
  letI := hFin
  refine ⟨Γ,hReg,hFin,fun B hB=>?_⟩
  dsimp only
  let ΓB := Γ.restrict ((Prod.fst : W×Y→W) ⁻¹' B)
  have hRB : ΓB.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  have hAe (H : Set (W×Y)) (hH : IsCompact H) :
      AEMeasurable (fun w=>K w (compactRadonSection H w)) (m.restrict B) :=
    (radon_section_aemeasurable_pieces K m hM C hC hFull hK H hH).mono_measure
      Measure.restrict_le_self
  refine ⟨hRB,fun H hH=>?_,?_⟩
  · change (ΓB H).toReal = ∫ w,(K w (compactRadonSection H w)).toReal ∂m.restrict B
    rw [integral_toReal (hAe H hH) (ae_of_all _ (fun w=>measure_lt_top _ _)),hRestr B hB H hH]
  · intro H hMono hH
    have hSec (w : W) : K w (compactRadonSection (⋃ n,H n) w) =
        ⨆ n,K w (compactRadonSection (H n) w) := by
      simp only [compactRadonSection,preimage_iUnion]
      have hm : Monotone (fun n=>(fun y=>(w,y)) ⁻¹' H n) := by
        intro i j hij
        exact preimage_mono (hMono hij)
      exact hm.measure_iUnion
    have hMeas : AEMeasurable (fun w=>K w (compactRadonSection (⋃ n,H n) w)) (m.restrict B) := by
      simp_rw [hSec]
      exact AEMeasurable.iSup (fun n=>hAe (H n) (hH n))
    change (ΓB (⋃ n,H n)).toReal =
      ∫ w,(K w (compactRadonSection (⋃ n,H n) w)).toReal ∂m.restrict B
    rw [integral_toReal hMeas (ae_of_all _ (fun w=>measure_lt_top _ _)),hMono.measure_iUnion]
    simp_rw [show ΓB=Γ.restrict ((Prod.fst : W×Y→W) ⁻¹' B) from rfl,hRestr B hB _ (hH _),hSec]
    congr 1
    symm
    apply lintegral_iSup' (fun n=>hAe (H n) (hH n))
    apply ae_of_all
    intro w i j hij
    exact measure_mono (preimage_mono (hMono hij))

theorem radon_law_unique_from_compact_sections {Γ Γ' : Measure (W×Y)}
    [IsFiniteMeasure Γ] [Γ.Regular] [IsFiniteMeasure Γ'] [Γ'.Regular]
    (hEq : ∀ H : Set (W×Y),IsCompact H → Γ H=Γ' H) : Γ=Γ' := by
  ext B hB
  apply le_antisymm
  · apply le_of_forall_lt
    intro r hr
    obtain ⟨H,hHB,hHC,hrH⟩ := hB.exists_lt_isCompact_of_ne_top (μ:=Γ) (measure_ne_top Γ B) hr
    exact hrH.trans_le ((hEq H hHC).trans_le (measure_mono hHB))
  · apply le_of_forall_lt
    intro r hr
    obtain ⟨H,hHB,hHC,hrH⟩ := hB.exists_lt_isCompact_of_ne_top (μ:=Γ') (measure_ne_top Γ' B) hr
    exact hrH.trans_le ((hEq H hHC).symm.trans_le (measure_mono hHB))

#print axioms radon_kernel_section_equations_real
#print axioms radon_law_unique_from_compact_sections
end CompactRadonCharts
end
end InvariantsAndUniversality.MeasureGeometry
