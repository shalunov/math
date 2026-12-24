import IUCantorHaarPrefixDifferentiationStock
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

def dyadicHorizontalSection (F : Set (Cantor×Cantor)) (b : Cantor) : Set Cantor :=
  {a | (a,b)∈F}

theorem dyadicHorizontalSection_measurable {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (b : Cantor) : MeasurableSet (dyadicHorizontalSection F b) :=
  (measurable_id.prodMk measurable_const) mF

def dyadicSectionDensity (F : Set (Cantor×Cantor)) (n : ℕ) (p : Cantor×Cantor) : ℝ :=
  cantorPrefixObservations.density fairHaar (dyadicHorizontalSection F p.2) n p.1

theorem dyadicSectionDensity_measurable {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (n : ℕ) : Measurable (dyadicSectionDensity F n) := by
  let D : Set ((Cantor×Cantor)×Cantor) :=
    {q | cantorPrefix n q.2=cantorPrefix n q.1.1 ∧ (q.2,q.1.2)∈F}
  have mPrefix : Measurable (cantorPrefix n) := measurable_pi_iff.mpr fun i=>measurable_pi_apply i.val
  have mD : MeasurableSet D :=
    (measurableSet_eq_fun (mPrefix.comp measurable_snd)
      (mPrefix.comp (measurable_fst.comp measurable_fst))).inter
      ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)) mF)
  let c := cantorPrefixObservations.cell n (fun _=>false)
  have hden (p : Cantor×Cantor) : fairHaar.real (cantorPrefixObservations.cell n p.1)=fairHaar.real c := by
    simp only [c,measureReal_def,cantorPrefixObservations_cell,haar_cylinder_eq n p.1 (fun _=>false)]
  have h : dyadicSectionDensity F n =
      fun p => (fairHaar ((Prod.mk p) ⁻¹' D)).toReal / fairHaar.real c := by
    funext p
    unfold dyadicSectionDensity PrefixObservations.density
    rw [hden]
    rfl
  rw [h]
  exact (measurable_measure_prodMk_left mD).ennreal_toReal.div_const _

theorem measurableSet_tendsto_real_value {X : Type*} [MeasurableSpace X] {f : ℕ→X→ℝ}
    {g : X→ℝ} (mf : ∀ n,Measurable (f n)) (mg : Measurable g) :
    MeasurableSet {x | Tendsto (fun n=>f n x) atTop (𝓝 (g x))} := by
  have he : {x | Tendsto (fun n=>f n x) atTop (𝓝 (g x))} =
      {x | Tendsto (fun n=>f n x - g x) atTop (𝓝 0)} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      simpa only [sub_self] using h.sub (tendsto_const_nhds (x:=g x))
    · intro h
      simpa only [sub_add_cancel,zero_add] using h.add (tendsto_const_nhds (x:=g x))
  rw [he]
  exact measurableSet_tendsto (𝓝 0) (fun n=>(mf n).sub mg)

theorem haar_section_dyadic_density_ae {F : Set (Cantor×Cantor)} (mF : MeasurableSet F) :
    ∀ᵐ p ∂fairHaar.prod fairHaar,Tendsto (fun n=>dyadicSectionDensity F n p)
      atTop (𝓝 (F.indicator (1 : (Cantor×Cantor)→ℝ) p)) := by
  let P : Set (Cantor×Cantor) :=
    {p | Tendsto (fun n=>dyadicSectionDensity F n p) atTop
      (𝓝 (F.indicator (1 : (Cantor×Cantor)→ℝ) p))}
  have mP : MeasurableSet P := measurableSet_tendsto_real_value
    (dyadicSectionDensity_measurable mF) (measurable_const.indicator mF)
  have hs : ∀ᵐ p ∂fairHaar.prod fairHaar,Prod.swap p∈P :=
    (Measure.ae_prod_iff_ae_ae (mP.preimage measurable_swap)).mpr (Eventually.of_forall fun b=>by
      have hb := haar_dyadic_density_ae _ (dyadicHorizontalSection_measurable mF b)
      refine hb.mono fun a ha=>?_ 
      have hh : (dyadicHorizontalSection F b).indicator (1 : Cantor→ℝ) a =
          F.indicator (1 : (Cantor×Cantor)→ℝ) (a,b) := by
        by_cases h : (a,b)∈F
        · have h' : a∈dyadicHorizontalSection F b := h
          rw [indicator_of_mem h',indicator_of_mem h]
          rfl
        · have h' : a∉dyadicHorizontalSection F b := h
          rw [indicator_of_notMem h',indicator_of_notMem h]
      simpa only [P,mem_ofPred_eq,dyadicSectionDensity,Prod.swap,hh] using ha)
  have h := (Measure.measurePreserving_swap (μ:=fairHaar) (ν:=fairHaar)).quasiMeasurePreserving.ae hs
  exact h.mono fun q hq=>by simpa only [P,mem_ofPred_eq,Prod.swap_swap] using hq

def SwapInvariant (F : Set (Cantor×Cantor)) : Prop :=
  ∀ p,p∈F ↔ Prod.swap p∈F

theorem joint_dyadic_density_swap {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (sF : SwapInvariant F) (n : ℕ) (p : Cantor×Cantor) :
    cantorPairPrefixObservations.density (fairHaar.prod fairHaar) F n (Prod.swap p) =
      cantorPairPrefixObservations.density (fairHaar.prod fairHaar) F n p := by
  have hCell : Prod.swap ⁻¹' cantorPairPrefixObservations.cell n (Prod.swap p) =
      cantorPairPrefixObservations.cell n p := by
    rw [cantorPairPrefixObservations_cell,cantorPairPrefixObservations_cell]
    exact preimage_swap_prod _ _
  have hF : Prod.swap ⁻¹' F=F := Set.ext fun z=>(sF z).symm
  unfold PrefixObservations.density
  simp only [measureReal_def]
  rw [←(Measure.measurePreserving_swap (μ:=fairHaar) (ν:=fairHaar)).measure_preimage
      ((cantorPairPrefixObservations.cell_measurable n (Prod.swap p)).inter mF).nullMeasurableSet,
    ←(Measure.measurePreserving_swap (μ:=fairHaar) (ν:=fairHaar)).measure_preimage
      (cantorPairPrefixObservations.cell_measurable n (Prod.swap p)).nullMeasurableSet,
    preimage_inter,hCell,hF]

/-- The three literal density tests in the Haar proof. -/
def goodDyadicPairs (F : Set (Cantor×Cantor)) : Set (Cantor×Cantor) :=
  {p | p∈F ∧
    Tendsto (fun n=>cantorPairPrefixObservations.density (fairHaar.prod fairHaar) F n p) atTop (𝓝 1) ∧
    Tendsto (fun n=>dyadicSectionDensity F n p) atTop (𝓝 1) ∧
    Tendsto (fun n=>dyadicSectionDensity F n (Prod.swap p)) atTop (𝓝 1)}

theorem goodDyadicPairs_measurable {F : Set (Cantor×Cantor)} (mF : MeasurableSet F) :
    MeasurableSet (goodDyadicPairs F) := by
  refine mF.inter ((measurableSet_tendsto (𝓝 1)
    (cantorPairPrefixObservations.measurable_density _ _ mF haar_pair_prefix_real_ne_zero)).inter ?_)
  exact (measurableSet_tendsto (𝓝 1) (dyadicSectionDensity_measurable mF)).inter
    (measurableSet_tendsto (𝓝 1) fun n=>(dyadicSectionDensity_measurable mF n).comp measurable_swap)

theorem goodDyadicPairs_subset (F : Set (Cantor×Cantor)) : goodDyadicPairs F⊆F :=
  fun _ h=>h.1

theorem goodDyadicPairs_symmetric {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (sF : SwapInvariant F) : SwapInvariant (goodDyadicPairs F) := by
  intro p
  simp only [goodDyadicPairs,mem_ofPred_eq,Prod.swap_swap,(sF p).symm,joint_dyadic_density_swap mF sF]
  tauto

theorem goodDyadicPairs_nullDiff {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (sF : SwapInvariant F) : (fairHaar.prod fairHaar) (SDiff.sdiff F (goodDyadicPairs F))=0 := by
  have hS := haar_section_dyadic_density_ae mF
  have hSr := (Measure.measurePreserving_swap (μ:=fairHaar) (ν:=fairHaar)).quasiMeasurePreserving.ae hS
  have ha : ∀ᵐ p ∂fairHaar.prod fairHaar,p∈F → p∈goodDyadicPairs F := by
    filter_upwards [haar_joint_dyadic_density_ae _ mF,hS,hSr] with p hJ hL hR hF
    rw [indicator_of_mem hF] at hJ hL
    rw [indicator_of_mem ((sF p).mp hF)] at hR
    exact ⟨hF,hJ,hL,hR⟩
  exact measure_eq_zero_iff_ae_notMem.mpr (ha.mono fun _ h hn=>hn.2 (h hn.1))

#print axioms haar_section_dyadic_density_ae
#print axioms goodDyadicPairs_nullDiff

def haarCylinderProbability (n : ℕ) (a : Cantor) : Measure Cantor :=
  (fairHaar (cantorPrefixObservations.cell n a))⁻¹ •
    fairHaar.restrict (cantorPrefixObservations.cell n a)

instance haarCylinderProbability_prob (n : ℕ) (a : Cantor) :
    IsProbabilityMeasure (haarCylinderProbability n a) := by
  have hn : fairHaar (cantorPrefixObservations.cell n a)≠0 := by
    rw [cantorPrefixObservations_cell]
    exact haar_cylinder_ne_zero n a
  refine ⟨?_⟩
  simp only [haarCylinderProbability,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,smul_eq_mul,ENNReal.inv_mul_cancel hn (measure_ne_top fairHaar _)]

theorem haarCylinderProbability_real (n : ℕ) (a : Cantor) {B : Set Cantor} (mB : MeasurableSet B) :
    (haarCylinderProbability n a).real B=cantorPrefixObservations.density fairHaar B n a := by
  simp only [haarCylinderProbability,PrefixObservations.density,measureReal_def,Measure.smul_apply,
    Measure.restrict_apply mB,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [div_eq_inv_mul,inter_comm]

theorem haarCylinderProbability_integral (n : ℕ) (a : Cantor) (f : Cantor→ℝ) :
    ∫ x, f x ∂haarCylinderProbability n a =
      (∫ x in cantorPrefixObservations.cell n a,f x ∂fairHaar) /
        fairHaar.real (cantorPrefixObservations.cell n a) := by
  rw [haarCylinderProbability,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]
  rfl

def dyadicVerticalSection (F : Set (Cantor×Cantor)) (a : Cantor) : Set Cantor :=
  {b | (a,b)∈F}

def sectionVariation (F : Set (Cantor×Cantor)) (a x : Cantor) : ℝ :=
  fairHaar.real (symmDiff (dyadicVerticalSection F x) (dyadicVerticalSection F a))

theorem sectionVariation_measurable {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (a : Cantor) : Measurable (sectionVariation F a) := by
  let S := symmDiff F (Prod.snd ⁻¹' dyadicVerticalSection F a)
  have ms : MeasurableSet S :=
    mF.symmDiff (measurable_snd (measurable_prodMk_left mF))
  have he : sectionVariation F a = fun x=> (fairHaar ((Prod.mk x) ⁻¹' S)).toReal := rfl
  rw [he]
  exact (measurable_measure_prodMk_left ms).ennreal_toReal

theorem sectionVariation_average_eq {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (a : Cantor) (n : ℕ) :
    (∫ x in cantorPrefixObservations.cell n a,sectionVariation F a x ∂fairHaar) /
        fairHaar.real (cantorPrefixObservations.cell n a) =
      ∫ b, |dyadicSectionDensity F n (a,b) - F.indicator (1 : (Cantor×Cantor)→ℝ) (a,b)| ∂fairHaar := by
  let ρ := haarCylinderProbability n a
  let S := symmDiff F (Prod.snd ⁻¹' dyadicVerticalSection F a)
  have mS : MeasurableSet S := mF.symmDiff (measurable_snd (measurable_prodMk_left mF))
  let f := S.indicator (1 : (Cantor×Cantor)→ℝ)
  have hf : Integrable f (ρ.prod fairHaar) := (integrable_const (1 : ℝ)).indicator mS
  have hLeft (x : Cantor) : ∫ b, f (x,b) ∂fairHaar = sectionVariation F a x := by
    change ∫ b, ((Prod.mk x) ⁻¹' S).indicator (1 : Cantor→ℝ) b ∂fairHaar = _
    rw [integral_indicator_one (measurable_prodMk_left mS)]
    rfl
  have hRight (b : Cantor) : ∫ x, f (x,b) ∂ρ =
      |dyadicSectionDensity F n (a,b) - F.indicator (1 : (Cantor×Cantor)→ℝ) (a,b)| := by
    let B := dyadicHorizontalSection F b
    have mB := dyadicHorizontalSection_measurable mF b
    have he : ρ.real B=dyadicSectionDensity F n (a,b) :=
      haarCylinderProbability_real n a mB
    have nneg : 0≤ρ.real B := ENNReal.toReal_nonneg
    have ub : ρ.real B≤1 := by
      rw [←probReal_univ (μ:=ρ)]
      exact measureReal_mono (subset_univ _)
    by_cases h : (a,b)∈F
    · have hEq : (fun x => f (x,b)) = Bᶜ.indicator (1 : Cantor→ℝ) := by
        funext x
        have hn : (x,b)∈S ↔ x∈Bᶜ  := by simp [S,B,dyadicHorizontalSection,dyadicVerticalSection,
          mem_symmDiff,h]
        by_cases h' : x∈Bᶜ
        · rw [show f (x,b)=1 from indicator_of_mem (hn.mpr h') _,indicator_of_mem h']; rfl
        · rw [show f (x,b)=0 from indicator_of_notMem (mt hn.mp h') _,indicator_of_notMem h']
      rw [hEq,integral_indicator_one mB.compl,measureReal_compl mB,probReal_univ,
        indicator_of_mem h,Pi.one_apply,←he,abs_of_nonpos (sub_nonpos.mpr ub)]
      ring
    · have hEq : (fun x => f (x,b)) = B.indicator (1 : Cantor→ℝ) := by
        funext x
        have hn : (x,b)∈S ↔ x∈B  := by simp [S,B,dyadicHorizontalSection,dyadicVerticalSection,
          mem_symmDiff,h]
        by_cases h' : x∈B
        · rw [show f (x,b)=1 from indicator_of_mem (hn.mpr h') _,indicator_of_mem h']; rfl
        · rw [show f (x,b)=0 from indicator_of_notMem (mt hn.mp h') _,indicator_of_notMem h']
      rw [hEq,integral_indicator_one mB,indicator_of_notMem h,←he,sub_zero,abs_of_nonneg nneg]
  have eq := (integral_prod f hf).symm.trans (integral_prod_symm f hf)
  simp_rw [hLeft,hRight] at eq
  rw [←haarCylinderProbability_integral n a]
  exact eq

theorem dyadicSectionDensity_unitInterval {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (n : ℕ) (p : Cantor×Cantor) : dyadicSectionDensity F n p∈Set.Icc (0 : ℝ) 1 := by
  change cantorPrefixObservations.density fairHaar (dyadicHorizontalSection F p.2) n p.1∈Set.Icc 0 1
  rw [←haarCylinderProbability_real n p.1 (dyadicHorizontalSection_measurable mF p.2)]
  exact ⟨ENNReal.toReal_nonneg,
    (measureReal_mono (μ:=haarCylinderProbability n p.1) (subset_univ _)).trans_eq probReal_univ⟩

/-- The actual L¹ sectional readout convergence used in Eq. (4.2). -/
theorem haar_L1_section_variation_ae {F : Set (Cantor×Cantor)} (mF : MeasurableSet F) :
    ∀ᵐ a ∂fairHaar,Tendsto (fun n=>
      (∫ x in cantorPrefixObservations.cell n a,sectionVariation F a x ∂fairHaar) /
        fairHaar.real (cantorPrefixObservations.cell n a)) atTop (𝓝 0) := by
  have hs := Measure.ae_ae_of_ae_prod (haar_section_dyadic_density_ae mF)
  filter_upwards [hs] with a ha
  let r (n : ℕ) (b : Cantor) : ℝ :=
    |dyadicSectionDensity F n (a,b) - F.indicator (1 : (Cantor×Cantor)→ℝ) (a,b)|
  have mr (n : ℕ) : Measurable (r n) :=
    (continuous_abs.measurable.comp ((dyadicSectionDensity_measurable mF n).sub
      (measurable_const.indicator mF))).comp measurable_prodMk_left
  have ub (n : ℕ) (b : Cantor) : ‖r n b‖≤1 := by
    have hh := dyadicSectionDensity_unitInterval mF n (a,b)
    have hi : F.indicator (1 : (Cantor×Cantor)→ℝ) (a,b)∈Set.Icc (0 : ℝ) 1 := by
      by_cases h : (a,b)∈F <;> simp [h]
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    exact ⟨by linarith [hh.1,hi.2],by linarith [hh.2,hi.1]⟩
  have hlim : ∀ᵐ b ∂fairHaar,Tendsto (fun n=>r n b) atTop (𝓝 0) :=
    ha.mono fun b hb=>by
      simpa only [r,sub_self,abs_zero] using (hb.sub (tendsto_const_nhds (x:=F.indicator (1 : (Cantor×Cantor)→ℝ) (a,b)))).abs
  have ht := tendsto_integral_of_dominated_convergence (fun _ : Cantor=>(1 : ℝ))
    (fun n=>(mr n).aestronglyMeasurable) (integrable_const _)
    (fun n=>Eventually.of_forall (ub n)) hlim
  simpa only [sectionVariation_average_eq mF a,integral_zero,r] using ht

#print axioms sectionVariation_average_eq
#print axioms haar_L1_section_variation_ae

end
end InvariantsUniversality.Chapter4.Eggleston
