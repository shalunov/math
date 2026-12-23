
module
public import CompactExtremeObservation
import all CompactExtremeObservation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import all MinimaxRecovery
public import AdditionalMomentConstraints
import all AdditionalMomentConstraints
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators Topology symmDiff
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

section RadonBaseReads
variable {S X : Type*}
variable [TopologicalSpace S] [T2Space S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (p : C(S,X)) (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]

theorem radon_urysohn_approx_patch (B : Set X) (hB : MeasurableSet B)
    (δ : ℝ≥0∞) (hδ : 0<δ) :
    ∃ (g : C(X,ℝ)) (E : Set X), MeasurableSet E ∧ μ E<δ ∧
      (∀ x, 0≤g x ∧ g x≤1) ∧ ∀ x∉E,g x=B.indicator (1:X→ℝ) x := by
  have hPos : δ/2≠0 := (ENNReal.half_pos hδ.ne').ne'
  obtain ⟨K,hKB,hK,hKe⟩ := hB.exists_isCompact_sdiff_lt (measure_ne_top μ B) hPos
  obtain ⟨U,hBU,hU,_,hUe⟩ := hB.exists_isOpen_sdiff_lt (measure_ne_top μ B) hPos
  obtain ⟨f,h0,h1,hf⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK.isClosed
    (disjoint_left.mpr fun x hC hKx => hC (hBU (hKB hKx)))
  let E := U\K
  have hE : MeasurableSet E := hU.measurableSet.diff hK.isClosed.measurableSet
  have hsub : E⊆(U\B)∪(B\K) := by
    intro x hx
    by_cases h : x∈B
    · exact Or.inr ⟨h,hx.2⟩
    · exact Or.inl ⟨hx.1,h⟩
  have hEδ : μ E<δ := (measure_mono hsub).trans_lt
    ((measure_union_le _ _).trans_lt ((ENNReal.add_lt_add hUe hKe).trans_eq (ENNReal.add_halves δ)))
  refine ⟨f,E,hE,hEδ,hf,fun x hx => ?_⟩
  by_cases h : x∈K
  · rw [indicator_of_mem (hKB h)]
    exact h1 h
  · have h' : x∈Uᶜ := fun hU' => hx ⟨hU',h⟩
    rw [indicator_of_notMem (fun hB' => h' (hBU hB'))]
    exact h0 h'

theorem narrow_weighted_cut_uniform (a : ActualNarrowRadonLaw S) (hA : a.law.map p≤μ)
    (B E : Set X) (hB : MeasurableSet B) (hE : MeasurableSet E) (g : C(X,ℝ))
    (hg : ∀ x,0≤g x ∧ g x≤1) (hExact : ∀ x∉E,g x=B.indicator (1:X→ℝ) x) (f : C(S,ℝ)) :
    |(∫ x in p⁻¹' B, f x ∂a.law)-actualNarrowRead a (f*(g.comp p))| ≤ μ.real E * ‖f‖ := by
  have hBp := p.continuous.measurable hB
  have hEp := p.continuous.measurable hE
  have hF : Integrable (fun x => f x) a.law := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hG : Integrable (fun x => (f*(g.comp p)) x) a.law :=
    (f*(g.comp p)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : Integrable ((p⁻¹' B).indicator fun x => f x) a.law :=
    (integrable_indicator_iff hBp).mpr hF.integrableOn
  change |(∫ x in p⁻¹' B, f x ∂a.law)-(∫ x, (f*(g.comp p)) x ∂a.law)|≤_
  rw [← integral_indicator hBp,← integral_sub hI hG,← Real.norm_eq_abs]
  have hBound : ∀ x, ‖(p⁻¹' B).indicator (fun x => f x) x - (f*(g.comp p)) x‖≤
      (p⁻¹' E).indicator (fun _ => ‖f‖) x := by
    intro x
    by_cases hx : p x∈E
    · rw [indicator_of_mem (show x∈p⁻¹' E from hx)]
      change |(p⁻¹' B).indicator (fun x => f x) x - f x*g (p x)|≤_
      by_cases hb : p x∈B
      · rw [indicator_of_mem (show x∈p⁻¹' B from hb),show f x-f x*g (p x)=f x*(1-g (p x)) by ring,abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (hg _).2)]
        have hh : |f x|≤‖f‖ := f.norm_coe_le_norm x
        exact (mul_le_mul_of_nonneg_left (by linarith [(hg (p x)).1] : 1-g (p x)≤1)
          (abs_nonneg _)).trans (by rwa [mul_one])
      · rw [indicator_of_notMem (show x∉p⁻¹' B from hb),zero_sub,abs_neg,abs_mul,abs_of_nonneg (hg _).1]
        exact (mul_le_mul_of_nonneg_left (hg (p x)).2 (abs_nonneg _)).trans
          (by simpa using f.norm_coe_le_norm x)
    · rw [indicator_of_notMem (show x∉p⁻¹' E from hx)]
      change |(p⁻¹' B).indicator (fun x => f x) x - f x*g (p x)|≤0
      have hh := hExact (p x) hx
      by_cases h : p x∈B
      · rw [indicator_of_mem h,Pi.one_apply] at hh
        rw [indicator_of_mem (show x∈p⁻¹' B from h),hh,mul_one,sub_self,abs_zero]
      · rw [indicator_of_notMem h] at hh
        rw [indicator_of_notMem (show x∉p⁻¹' B from h),hh,mul_zero,sub_zero,abs_zero]
  have hI' : Integrable ((p⁻¹' E).indicator (fun _ => ‖f‖)) a.law :=
    (integrable_const _).indicator hEp
  refine (norm_integral_le_of_norm_le hI' (Eventually.of_forall hBound)).trans ?_
  rw [integral_indicator hEp,setIntegral_const,smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold Measure.real
  rw [← Measure.map_apply p.continuous.measurable hE]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hA E)

theorem narrow_weighted_cut_read_continuous (L : Set (ActualNarrowRadonLaw S))
    (hL : ∀ a∈L,a.law.map p≤μ) (B : Set X) (hB : MeasurableSet B) (f : C(S,ℝ)) :
    ContinuousOn (fun a : ActualNarrowRadonLaw S => ∫ x in p⁻¹' B, f x ∂a.law) L := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hN : 0<‖f‖+1 := by positivity
  let e := ε / (3*(‖f‖+1))
  have he : 0<e := by positivity
  obtain ⟨g,E,hE,hEsmall,hg,hExact⟩ :=
    radon_urysohn_approx_patch μ B hB (ENNReal.ofReal e) (ENNReal.ofReal_pos.mpr he)
  have hErr (a : L) : |(∫ x in p⁻¹' B, f x ∂a.1.law)-actualNarrowRead a.1 (f*(g.comp p))|<ε/3 := by
    refine (narrow_weighted_cut_uniform p μ a.1 (hL _ a.2) B E hB hE g hg hExact f).trans_lt ?_
    have hMeas : μ.real E≤e := by
      unfold Measure.real
      simpa only [ENNReal.toReal_ofReal he.le] using
        (ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r:=e)) hEsmall.le)
    calc
      _ ≤ e*‖f‖ := mul_le_mul_of_nonneg_right hMeas (norm_nonneg _)
      _ < e*(‖f‖+1) := mul_lt_mul_of_pos_left (by linarith) he
      _ = ε/3 := by dsimp only [e]; field_simp
  have hCont : Continuous fun a : L => actualNarrowRead a.1 (f*(g.comp p)) :=
    (actualNarrowRead_continuous _).comp continuous_subtype_val
  have hCont' := Metric.continuousAt_iff'.mp (hCont.continuousAt (x:=a)) (ε/3) (by positivity)
  filter_upwards [hCont'] with b hb
  change |(∫ x in p⁻¹' B, f x ∂b.1.law)-(∫ x in p⁻¹' B, f x ∂a.1.law)|<ε
  have hb' := hErr b
  have ha' := hErr a
  rw [Real.dist_eq] at hb
  rw [abs_lt] at hb' ha' hb ⊢
  constructor <;> linarith

#print axioms narrow_weighted_cut_read_continuous
end RadonBaseReads

section ExactTraceDisagreement
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)] {p : S→X}
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem finite_lift_weighted_combo (u v : Measure S) (hu : u∈range P) (hv : v∈range P)
    (s t : ℝ≥0∞) (h : s+t=1) : s•u+t•v∈range P := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  have he : (s•P i+t•P j).map p=μ := by
    rw [Measure.map_add _ _ hp,Measure.map_smul _ hp.aemeasurable,Measure.map_smul _ hp.aemeasurable,
      hP i,hP j,← add_smul,h,one_smul]
  letI := measure_solidHull_finite hp he.le
  exact hFull _ (((CountablyGeneratedAC.generator P i).smul s).add ((CountablyGeneratedAC.generator P j).smul t)) he

theorem finite_positive_scalar_cancel {a b : Measure S} (s : ℝ≥0∞) (hs : s≠0) (hFin : s≠∞)
    (h : s•a=s•b) : a=b := by
  ext1 U hU
  have he := congrArg (fun m : Measure S => m U) h
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul] at he
  exact (ENNReal.mul_right_inj hs hFin).mp he

include hp hP hFull in
theorem liftRangeMidpointExtreme_iff_trace (i : Y) :
    LiftRangeMidpointExtreme (P i) P ↔ EventTrace p (P i) := by
  rw [← actualLift_affineExtreme_iff_trace hp hP hFull i]
  constructor
  · intro hm a ha b hb s t hs ht hst hE
    have hfs : s≠∞ := ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞)≠∞)
      (hst ▸ (self_le_add_right s t))
    have hft : t≠∞ := ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞)≠∞)
      (hst ▸ (self_le_add_left t s))
    have aux (a b : Measure S) (ha : a∈range P) (hb : b∈range P)
        (s t : ℝ≥0∞) (hs : s≠0) (hfs : s≠∞)
        (hst : s+t=1) (hE : s•a+t•b=P i) (hle : s≤t) : a=P i ∧ b=P i := by
      have hc : (s+s)+(t-s)=1 := by rw [add_assoc,add_comm s (t-s),tsub_add_cancel_of_le hle,hst]
      let u := (s+s)•a+(t-s)•b
      have hu : u∈range P := finite_lift_weighted_combo hp hP hFull a b ha hb _ _ hc
      have hMul : t+t=(t-s)+1 := by
        calc
          _ = ((t-s)+s)+t := by rw [tsub_add_cancel_of_le hle]
          _ = _ := by rw [add_assoc,hst]
      have hMid : u+b=P i+P i := by
        rw [← hE,← one_smul ℝ≥0∞ b,show u=(s+s)•a+(t-s)•b from rfl,
          add_assoc,← add_smul,← hMul,add_smul,add_smul]
        simp only [one_smul]
        ac_rfl
      have hBe := (hm.2 u hu b hb hMid).2
      refine ⟨finite_positive_scalar_cancel s hs hfs ?_,hBe⟩
      have hEq : s•a+t•b=s•b+t•b := by rw [← add_smul,hst,one_smul,hE,hBe]
      have hfinT : t≠∞ := ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞)≠∞)
        (hst ▸ (self_le_add_left t s))
      obtain ⟨j,hj⟩ := hb
      letI : IsFiniteMeasure b := hj ▸ inferInstanceAs (IsFiniteMeasure (P j))
      have hAb : s•a=s•b := by
        ext1 E hE
        have he := congrArg (fun m : Measure S => m E) hEq
        rw [Measure.add_apply,Measure.add_apply] at he
        have hFinite : (t•b) E≠∞ := by
          rw [Measure.smul_apply,smul_eq_mul]
          exact (ENNReal.mul_lt_top hfinT.lt_top (measure_lt_top _ _)).ne
        exact (ENNReal.add_left_inj hFinite).mp he
      exact hAb.trans (congrArg (fun x : Measure S => s•x) hBe)
    rcases le_total s t with h | h
    · exact aux a b ha hb s t hs hfs hst hE h
    · exact (aux b a hb ha t s ht hft (add_comm t s ▸ hst) (add_comm (t•b) (s•a) ▸ hE) h).symm
  · intro h
    refine ⟨⟨i,rfl⟩,fun a ha b hb hE => ?_⟩
    apply h a ha b hb (1/2) (1/2) (by norm_num) (by norm_num) (by exact ENNReal.add_halves 1)
    rw [← smul_add,hE,smul_add,← add_smul,ENNReal.add_halves,one_smul]

include hp in
theorem deterministic_actual_disagreement (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : EventTrace p a) (hb : EventTrace p b) (hma : a.map p=μ) (hmb : b.map p=μ) :
    ∃ D : Set X, MeasurableSet D ∧ a.restrict (p⁻¹'Dᶜ)=b.restrict (p⁻¹'Dᶜ) ∧
      a.restrict (p⁻¹'D) ⟂ₘ b.restrict (p⁻¹'D) := by
  let G (_ : Unit) := b
  let k := a⊓b
  let d := finiteBandRest G a
  have hK := deterministic_principalPart_eq_inf hp a b hb (hma.trans_le hmb.ge)
  have hd : k+d=a := by
    change (a⊓b)+finiteBandRest G a=a
    exact congrArg (fun r : Measure S => r+finiteBandRest G a) hK.symm |>.trans
      (finiteBandPart_add_rest G a)
  have hs : d ⟂ₘ b := finiteBandRest_singular G a ()
  have hda : d≤a := (Measure.le_add_left le_rfl).trans_eq hd
  let C := hs.nullSet
  have hC : MeasurableSet C := hs.measurableSet_nullSet
  obtain ⟨E,hE,hEq⟩ := ha C hC
  have hD0 : d (p⁻¹'E)=0 :=
    (measure_congr ((Measure.absolutelyContinuous_of_le hda).ae_eq hEq)).symm.trans hs.measure_nullSet
  have hk0 : k (p⁻¹'E)ᶜ=0 := by
    refine (measure_congr ((Measure.absolutelyContinuous_of_le
      (show k≤a from inf_le_left)).ae_eq hEq.compl)).symm.trans ?_
    exact measure_mono_null (le_rfl : Cᶜ⊆Cᶜ)
      ((Measure.absolutelyContinuous_of_le (show k≤b from inf_le_right)) hs.measure_compl_nullSet)
  have hkA : a.restrict (p⁻¹'E)=k := by
    rw [← hd,Measure.restrict_add,Measure.restrict_eq_zero.mpr hD0,add_zero]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hk0)
  have hkB : b.restrict (p⁻¹'E)=k := by
    letI : IsFiniteMeasure k := isFiniteMeasure_of_le _ (show k≤a from inf_le_left)
    apply (Measure.eq_of_le_of_measure_univ_eq ?_ ?_).symm
    · rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hk0)]
      exact Measure.restrict_mono_measure inf_le_right _
    · rw [← hkA,Measure.restrict_apply MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,
        univ_inter,← Measure.map_apply hp hE,← Measure.map_apply hp hE,hma,hmb]
  refine ⟨Eᶜ,hE.compl,by simpa only [compl_compl] using hkA.trans hkB.symm,?_⟩
  have hz : k.restrict (p⁻¹'Eᶜ)=0 := by rw [preimage_compl,Measure.restrict_eq_zero]; exact hk0
  have he : a.restrict (p⁻¹'Eᶜ)=d.restrict (p⁻¹'Eᶜ) := by rw [← hd,Measure.restrict_add,hz,zero_add]
  rw [he]
  exact hs.mono Measure.restrict_le_self Measure.restrict_le_self

#print axioms liftRangeMidpointExtreme_iff_trace
#print axioms deterministic_actual_disagreement
end ExactTraceDisagreement

end
end InvariantsAndUniversality.MeasureGeometry
